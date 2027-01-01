#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
rm -f \
  verification/build.log \
  verification/prefix-algorithm-test.log \
  verification/radix-algorithm-test.log \
  verification/signed-expansion-test.log \
  verification/short-relations-test.log \
  verification/multiplication-quotient-test.log \
  verification/axioms.log \
  verification/source-audit.log
lake build 2>&1 | tee verification/build.log
lake env lean tests/PrefixAlgorithm.lean 2>&1 | tee verification/prefix-algorithm-test.log
lake env lean tests/RadixAlgorithm.lean 2>&1 | tee verification/radix-algorithm-test.log
lake env lean tests/SignedExpansion.lean 2>&1 | tee verification/signed-expansion-test.log
lake env lean tests/ShortRelations.lean 2>&1 | tee verification/short-relations-test.log
lake env lean tests/MultiplicationQuotient.lean 2>&1 | tee verification/multiplication-quotient-test.log
lake env lean BourbakiBoxSums/Audit.lean 2>&1 | tee verification/axioms.log
python3 - <<'PY' | tee verification/source-audit.log
from pathlib import Path
import re

def code_without_comments_or_strings(text: str) -> str:
    """Preserve positions while blanking nested comments, line comments and strings."""
    out = list(text)
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                out[i] = out[i + 1] = ' '
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                out[i] = out[i + 1] = ' '
                depth -= 1
                i += 2
            else:
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
        elif in_string:
            if text[i] == '\\' and i + 1 < len(text):
                out[i] = out[i + 1] = ' '
                i += 2
            elif text[i] == '"':
                out[i] = ' '
                in_string = False
                i += 1
            else:
                if text[i] != '\n':
                    out[i] = ' '
                i += 1
        elif text.startswith('--', i):
            while i < len(text) and text[i] != '\n':
                out[i] = ' '
                i += 1
        elif text.startswith('/-', i):
            out[i] = out[i + 1] = ' '
            depth = 1
            i += 2
        elif text[i] == '"':
            out[i] = ' '
            in_string = True
            i += 1
        else:
            i += 1
    if depth or in_string:
        raise SystemExit('Unterminated Lean comment or string during source audit.')
    return ''.join(out)

roots = [Path('BourbakiBoxSums.lean'), Path('BourbakiBoxSums'), Path('tests')]
paths = []
for root in roots:
    paths.extend([root] if root.is_file() else sorted(root.rglob('*.lean')))
for path in paths:
    code = code_without_comments_or_strings(path.read_text())
    for number, line in enumerate(code.splitlines(), 1):
        for match in re.finditer(r'\b(sorry|admit|native_decide|axiom)\b', line):
            token = match.group(1)
            raise SystemExit(f'Forbidden proof bypass at {path}:{number}: {token}')
print('Source audit: no proof holes or proof-bypass commands.')

lines = Path('verification/axioms.log').read_text().splitlines()
bad = [line for line in lines if 'sorryAx' in line]
if bad:
    raise SystemExit('Unexpected sorryAx dependencies:\n' + '\n'.join(bad))
required = (
    'theorem_C',
    'recoverDiscreteLog_sound',
    'recoverDiscreteLog_complete',
    'recoverDiscreteLog_queries_le',
    'lllLogCost_isBigO',
    'exists_exp_twoThirds_bound',
    'exists_exp_twoThirds_of_equation17LogBound',
    'equation17LogBound_of_raw',
    'manuscriptRadix_logBound_add',
    'radixLogBound_manuscript_hasse',
    'executableRadix_eq_manuscriptRadix',
    'exists_exp_twoThirds_of_rawEquation17Bound_hasse',
    'signedExpansion_reconstruct',
    'signedExpansion_length_le',
    'odd_mem_signedExpansion',
    'abs_mem_signedExpansion_lt',
    'exists_mem_initialBoxes_ordinaryDigits',
    'directionDelta_eq_shortRelations',
    'proj_kernelDirection_signedExpansion',
    'abs_shortRelation_le',
    'abs_inputDirection_le',
    'abs_kernelDirection_le',
    'netX_difference_identity',
    'summand_eq_zero_of_digit_eq_zero',
    'withSignedExpansion_digitIndex',
)
for name in required:
    if not any(name in line for line in lines):
        raise SystemExit(f'The axiom audit entry is missing: {name}')
print('Axiom audit: no audited theorem depends on sorryAx.')
PY
