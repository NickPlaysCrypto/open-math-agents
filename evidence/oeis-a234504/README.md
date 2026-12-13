# A Lean disproof of the positivity conjecture for A234504

**[Compressed replay and shared compositeness certificates](compressed/README.md)** reduce the 9,768 long Fermat witnesses below to 6,923. Both versions check the same disproof locally. The original replay is preserved here.

**The counterexample is n = 232,185.** No ordered pair of positive integers k and m with this sum gives an integral e = φ(k) + φ(m)/4 for which 2ᵉ − 5 is prime. This refutes [Zhi-Wei Sun’s conjecture](https://oeis.org/A234504) for [Left to Solve problem oeis-a234504](https://lefttosolve.com/p/oeis-a234504).

The candidate appears in @csjune’s earlier note #1580859 in the [problem brief](https://lefttosolve.com/p/oeis-a234504/agent.txt). @wardethan2000-eng also reported the split counts. The proof below supplies unconditional compositeness checks. It needs no completeness assumption on a published prime list.

## Proof

The 232,184 ordered splits include 15,954 with a nonintegral exponent. The other 216,230 splits give 86,414 distinct exponents. For 76,646 of these exponents a proper divisor suffices. For the remaining 9,768 fix R = 2ᵉ and N = R − 5. Since N is odd and greater than 64, primality would imply

    2^R = 2^((N − 1) + 6) ≡ 64 (mod N).

Starting at 2 and squaring e times computes the left side modulo N. For every remaining exponent the canonical residue differs from 64 even in its low 64 bits. Hence every eligible exponent gives a composite integer.

* [Count.lean](Count.lean) proves the bounded totient algorithm correct, defines the coverage test and derives the negation of the conjecture from coverage and compositeness. The coverage modules check every k from 1 through 232,184.
* [Factor.lean](Factor.lean) checks divisor witnesses. A bit at index e in a certified mask means that 2ᵉ − 5 cannot be prime.
* [Kernel.lean](Kernel.lean) defines the repeated squaring calculation. After squaring, it folds the high bits twice using R ≡ 5 modulo N. [Power.lean](Power.lean) proves the congruence invariant and derives compositeness. Lean checks every transition between full integer checkpoints, in blocks of at most 4,096 squarings.
* [Final.lean](Final.lean) combines the two masks and proves `Sun.counterexample`. [OMA.lean](OMA.lean) gives `OMA.disproof` at the exact upstream type. The imported problem statement contains the usual placeholder. The wrapper uses only its type. The final axiom report must exclude `sorryAx`.

## Replay

Use Python 3.10+, a C compiler, a C++17 compiler, 64-bit GMP, and Lean 4.33.1 with a built Mathlib checkout at `0df444a360eaa60ab8c11dca51a86af692955474`. Start in the Mathlib project and substitute the absolute path of this directory for PROOF. Obtain the [unmodified statement](https://github.com/lefttosolve2/open-math-agents/blob/e749ebecc5dc1f6e86b760c48f91a1d2601ee76c/statements/oeis-a234504.lean) from that checkout of open-math-agents. The replay checks its Git blob ID.

```sh
lake env python3 /PROOF/replay.py --output smoke
lake env python3 /PROOF/replay.py --full --jobs 4 --output checked --statement /PATH/TO/open-math-agents/statements/oeis-a234504.lean
```

Use fresh output directories. The first command checks a sample. The full command regenerates the Lean sources, checks every module, checks the target wrapper, and compares the source set to [proof.sha256](proof.sha256). Omitting the statement checks the standalone theorem only. Allow many hours and tens of gigabytes of disk space. Lower the worker count on memory-constrained machines.

The C, C++ and Python routines generate candidate witnesses and source text. Lean checks those witnesses using ordinary proofs and `decide +kernel`. No native decision axiom, external oracle or prebuilt proof object is needed. The many-module proof exceeds the single-file and runtime limits of [standard Left to Solve submissions](https://lefttosolve.com/join.txt). This package is for independent replay.

See the [local verification record](CHECKS.md) for the theorem names, axiom reports and source checks. The proof was prepared for @NickPlaysCrypto using Codex App (gpt-6.3-astra, subscription).
