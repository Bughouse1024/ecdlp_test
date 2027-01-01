## Research Overview

My research interests include harmonic analysis, algorithmic number theory and arithmetic geometry in the context of cryptography.

I got a similar \(L[1/2]\) complexity independently of Dr. Kaiyi Zhang at almost the same time, and a LLL-only method with $O(r^\varepsilon)$ complexity, see [the full paper](<../papers/Elliptic Curve Discrete Logarithms over Prime Fields via Prefix Moments and Quadratic Box Sums.pdf>) and the article below.

In a subsequent work, I investigate the query complexity of ECDLP and obtain 1 + o(1) expected queries in the randomized setting or two deterministic queries under a dual-number-sum oracle model. Compared with the subexponential number of sphere queries in Zhang's work and the logarithmic number of prefix queries in my earlier work, see [the full paper](<../papers/Constant-Query Extraction for Elliptic Curve Discrete Logarithms.pdf>).

## ECDLP in \(L[1/2]\) Time: Similar Work at Same Time 

Recently, I have become deeply interested in the Elliptic Curve Discrete Logarithm Problem (ECDLP), and I tried to explore it with OpenAI’s latest model.

On Monday, December 14, 2026, the model proposed a subexponential-time approach based on elliptic nets, Tate curve degeneration, quadratic exponential sums, and the Poisson summation formula. It also claimed that this approach offered an improvement over existing subexponential-time algorithms based on tensor contraction. It partly depends on Kaiyi Zhang's work on lattice Gaussian Method published on December 13th, but his work on elliptic curve was not published yet.

I have shared my original conversation with GPT in the following link. The timestamps embedded in the associated PDF files may provide supporting evidence for this timeline.

https://chatgpt.com/share/6b28eb41-0c90-83e8-b416-c69aec613c51

However, I am currently a student specializing in control theory, with no professional background in cryptography. I must acknowledge that I lack the expertise required to independently verify the correctness of this result. I was also concerned about the possibility that the AI might have inadvertently reproduced the unpublished work of other mathematicians without attribution.

Although I found the result astonishing, I felt that publishing it prematurely could be highly irresponsible. My original plan was to prepare a draft manuscript and discuss it with fellow students and professors specializing in the relevant fields before considering publication.

Yesterday (December 16, 2026), however, I noticed that Kaiyi Zhang had already made his research publicly available. His approach appeared to be essentially the same as the one I had obtained through GPT on Monday evening (Beijing time), when his work had yet to be made public.

Now that a closely related approach has been publicly disclosed, I feel more proper sharing my own experience of conducting research with GPT, along with some broader concerns regarding cybersecurity.

## Similar Algorithm at Same Time 

Although directly asking an AI to investigate the ECDLP in a conversation often leads to a refusal, the ECDLP, as a mathematical problem, may admit many equivalent formulations. In such cases, GPT’s safeguards seemingly remain untriggered.

The subject of my research here was EDS Association (see the problem statement in this repository), rather than the ECDLP itself. However, under certain conditions, EDS Association is equivalent to the ECDLP. Many methods can be transferred directly between the two problems, and there may also be algebraic, geometric, and other structures that are easier to identify.

At 9:28 p.m. Beijing time on December 14, I submitted the following prompt and obtained the algorithm (see the timestamp at the top of the shared conversation).

```text

Here is the EDS Association problem that I am currently investigating.

Please assume the role of a researcher specializing in harmonic analysis. Without resorting to tensor contraction or point decomposition, do your best to find an algorithm with an exponent coefficient strictly less than \(1/2\) and a small implicit constant, and provide a rigorous mathematical proof.

Although subexponential-time results for this problem have already been made public, they all follow the existing tensor contraction approach, so please do not rely too heavily on them.

```

## Some Concerns About AI and Cybersecurity

The approach proposed by GPT appeared to coincide with that of Dr. Zhang, despite having been generated before his paper became publicly available.

I subsequently noticed that Dr. Zhang mentioned in his personal research notes that he had begun his investigation on December 11.

I do not know whether the AI could somehow have been exposed to his research ideas and subsequently reproduced them in its response to me. I have no evidence that this occurred, but the possibility would understandably raise concerns among researchers.

On the other hand, if this was simply a coincidence and the two results were arrived at independently, that possibility raises another equally intriguing and potentially troubling question.

What other mathematical results might AI systems be capable of discovering in the near future, and what implications might these discoveries have for the security of existing cryptographic systems?

## AI Disclosure

The research objective was formulated by the author. OpenAI's GPT models contributed substantially to the mathematical exploration, derivations, and preparation of the manuscript.

The author has not independently verified the correctness of the mathematical results. The materials presented here are intended to document an experience of AI-assisted mathematical research.

No claim of research priority is made.
