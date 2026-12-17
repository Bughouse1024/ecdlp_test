"""Check one unsigned backup record and three signed credentials offline."""
import datetime, hashlib, io, json, os, re, ssl, struct, subprocess, sys, tempfile
from pathlib import Path

if not __debug__:
    sys.exit("Run Python without -O")
BASE = Path(__file__).resolve().parent
RECORDS = json.loads((BASE / "timestamps.json").read_text(encoding="utf8"))
PIN = "4c8ad434e01f769ac96dffc9729d702a0f20e55d891ebd86443c5cc8c2fab47c"
TSA = "e128fe87de1401a8ef2ed7accaa16f6cb2fcc13ce18a87ae3cdd7ac55573462e"
# Small definite-length CBOR and JUMBF readers, only for the profile used in this archive.
def readcb(f):
    tag=f.read(1)[0]
    major,n=tag>>5,tag&31
    if n>=24:
        assert n<28
        n=int.from_bytes(f.read(1<<(n-24)),'big')
    if major==0: return n
    if major==1: return -1-n
    if major==2: return f.read(n)
    if major==3: return f.read(n).decode()
    if major==4: return [readcb(f) for _ in range(n)]
    if major==5: return {readcb(f): readcb(f) for _ in range(n)}
    if major==6:
        assert n==18
        return readcb(f)
    if major==7: return {20:False,21:True,22:None}[n]
    raise ValueError()
def cbor(b):
    f=io.BytesIO(b)
    a=readcb(f)
    assert f.tell()==len(b)
    return a
def bs(x):
    n=len(x)
    if n<24: return bytes([0x40+n])+x
    if n<256:return b'\x58'+bytes([n])+x
    return b'\x59'+struct.pack('>H',n)+x
def boxes(b):
    i=0
    while i<len(b):
        n,t=struct.unpack_from('>I4s',b,i)
        assert 8<=n<=len(b)-i
        yield t,b[i+8:i+n]
        i+=n
def jumbs(b):
    for t,data in boxes(b):
        if t==b'jumb':
            k,v=next(boxes(data));assert k==b'jumd'
            label=v[17:].split(b'\x00')[0].decode()
            yield label,data
            yield from jumbs(data)

def sha(x):
    return hashlib.sha256(x).hexdigest()

def command(*args, data=None):
    result = subprocess.run(["openssl", *args], input=data, capture_output=True)
    if result.returncode:
        raise ValueError((result.stdout + result.stderr).decode(errors="replace"))
    return result.stdout

def cert(p):
    t = p.read_text(encoding="ascii").strip()
    assert t.count("BEGIN CERTIFICATE") == t.count("END CERTIFICATE") == 1
    return ssl.PEM_cert_to_DER_cert(t)

def check_backup(rec, original):
    assert rec["evidence_type"] == "unsigned_pdf_metadata"
    assert all(rec[k] is None for k in (
        "action_created_utc", "c2pa_data_sha256", "credential_sha256",
        "timestamp_sha256", "token_serial", "token_time_utc", "token_time_beijing"))
    beijing = datetime.timezone(datetime.timedelta(hours=8))
    for field in ("pdf_creation_time", "build_log_mtime", "library_created_at"):
        utc = datetime.datetime.fromisoformat(rec[field+"_utc"].replace("Z", "+00:00"))
        assert utc.utcoffset() == datetime.timedelta(0)
        assert utc.astimezone(beijing).isoformat() == rec[field+"_beijing"]
        if field == "pdf_creation_time":
            assert utc.strftime("D:%Y%m%d%H%M%S-00'00'") == rec["pdf_creation_date_raw"]
    print("EDS-early | UNSIGNED | PDF CreationDate", rec["pdf_creation_time_beijing"])
    print("  Time conversions agree. No timestamp authentication for this backup.")
    if original is None:
        print("  No backup supplied. Document bytes not checked in this run.")
        return
    pdf = Path(original).read_bytes()
    if len(pdf) != rec["pdf_bytes"] or sha(pdf) != rec["pdf_full_sha256"]:
        sys.exit("EDS-early: file differs from the recorded 17-page backup.")
    print("  Backup matches the recorded byte count and SHA-256.")

def check(key, original=None):
    rec, folder = RECORDS[key], BASE/key
    if key == "EDS-early":
        return check_backup(rec, original)
    root, tsa = BASE/"C2PA-Signer-Root.pem", BASE/"embedded-tsa-root.pem"
    assert sha(cert(root)) == PIN and sha(cert(tsa)) == TSA
    m = (folder/"credential.c2pa").read_bytes()
    assert len(m) == 24294 and sha(m) == rec["credential_sha256"]
    js = dict(jumbs(m))
    content = lambda label: dict(boxes(js[label]))[b"cbor"]
    claim = content("c2pa.claim.v2")
    obj = cbor(claim)
    assert obj["alg"] == "sha256"
    required = {"c2pa.icon", "c2pa.actions.v2", "c2pa.hash.data"}
    for ref in obj["created_assertions"]:
        label = ref["url"].rsplit("/",1)[-1]
        required.remove(label)
        assert hashlib.sha256(js[label]).digest() == ref["hash"]
    assert not required
    binding = cbor(content("c2pa.hash.data"))
    assert binding["alg"] == "sha256" and len(binding["exclusions"]) == 1
    assert binding["hash"].hex() == rec["c2pa_data_sha256"]
    action = cbor(content("c2pa.actions.v2"))["actions"][0]
    assert action["action"] == "c2pa.created" and action["when"] == rec["action_created_utc"]
    when = datetime.datetime.fromisoformat(action["when"].replace("Z", "+00:00"))
    timestamp = datetime.datetime.fromisoformat(rec["token_time_utc"])
    assert timestamp.astimezone(datetime.timezone(datetime.timedelta(hours=8))).isoformat() == rec["token_time_beijing"]
    protected, meta, empty, signature = cbor(content("c2pa.signature"))
    hdr = cbor(protected)
    leaf, intermediate = folder/"signer.pem", folder/"intermediate.pem"
    assert empty is None and hdr[1] == -37
    assert hdr[33] == [cert(leaf), cert(intermediate)]
    command("verify","-attime",str(int(when.timestamp())),"-CAfile",root,"-no-CApath","-no-CAstore","-untrusted",intermediate,leaf)
    to_sign = bytes([0x84,0x6a]) + b"Signature1" + bs(protected) + bs(b"") + bs(claim)
    with tempfile.TemporaryDirectory() as tmp:
        pub, sig = Path(tmp)/"public.pem", Path(tmp)/"claim.sig"
        pub.write_bytes(command("x509","-in",leaf,"-noout","-pubkey"))
        sig.write_bytes(signature)
        command("dgst","-sha256","-verify",pub,"-signature",sig,"-sigopt","rsa_padding_mode:pss",
                "-sigopt","rsa_pss_saltlen:32","-sigopt","rsa_mgf1_md:sha256",data=to_sign)
    token, cs = folder/"timestamp.tst", folder/"countersignature.cbor"
    assert cs.read_bytes() == bytes([0x84,0x70])+b"CounterSignature"+bs(protected)+bs(b"")+bs(bs(signature))
    assert meta["sigTst2"]["tstTokens"][0]["val"] == token.read_bytes()
    assert sha(token.read_bytes()) == rec["timestamp_sha256"]
    stamp_text = command("ts","-reply","-token_in","-in",token,"-text").decode()
    t = re.search(r"Time stamp: (.*) GMT",stamp_text)[1]
    assert datetime.datetime.strptime(t,"%b %d %H:%M:%S.%f %Y").replace(tzinfo=datetime.timezone.utc) == timestamp
    assert re.search(r"Serial number: (.*)", stamp_text)[1].lower() == rec["token_serial"].lower()
    command("ts","-verify","-token_in","-attime",str(int(timestamp.timestamp())),"-in",token,"-data",cs,"-CAfile",tsa)
    print(key, "signed action",action["when"],"| RFC 3161 (embedded TSA root only)",rec["token_time_beijing"])
    if original is None:
        print("  No PDF supplied. Document bytes not checked in this run.")
        return
    pdf=Path(original).read_bytes()
    exc=binding["exclusions"][0]
    i,j=exc["start"],exc["start"]+exc["length"]
    assert pdf[i:j] == m, "The embedded manifest differs. Check the selected version."
    assert hashlib.sha256(pdf[:i]+pdf[j:]).digest()==binding["hash"], "Signed document digest mismatch"
    assert len(pdf)==rec["pdf_bytes"] and sha(pdf)==rec["pdf_full_sha256"], "Full file differs"
    print("  PDF matches both signed data hash and recorded whole-file hash.")

if __name__=="__main__":
    keys=("EDS-early","EDS","ECDLP-early","ECDLP-later")
    if len(sys.argv)==1:
        for name in keys:
            check(name)
    elif len(sys.argv)==3 and sys.argv[1] in keys:
        check(sys.argv[1],sys.argv[2])
    else:
        sys.exit("Usage: python verify.py [EDS-early|EDS|ECDLP-early|ECDLP-later path-to-pdf]")
    if len(sys.argv) == 1 or sys.argv[1] != "EDS-early":
        print("Signed record checks passed. TSA root is NOT independently trusted. No revocation checks or authorship claims.")
