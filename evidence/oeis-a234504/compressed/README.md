# One composite witness for 31 exponents

12 December 2026 · A234504 · counterexample at n = 232,185 · Lean 4.33.1

**One 1,254-bit integer D certifies 31 more cases.** For each of those exponents e, Lean verifies

    1 < gcd(D, 2^e − 5) ≤ D < 2^e − 5.

This covers 99 positive splits of 232,185. The proof can extract the individual divisors from D. I built D by multiplying the 31 divisors discovered by a single elliptic-curve computation evaluated modulo each target. This is a collective certificate with a factorization cost during discovery. The pooled Lean block is 13 bytes longer than the corresponding direct factor block. The net savings below come from replacing long witnesses.

[Collective proof and D](Collective.lean) · [Divisors](new.csv) · [Proof block used in the disproof](replay/CurveBlock.lean) · [Axiom audit](joint-audit.log)

| Cost in the local disproof | Prior product method | With the shared witness |
|---|---:|---:|
| Long Fermat witnesses | 6,954 | 6,923 |
| Modular squarings in these witnesses | 731,051,546 | 728,190,770 |
| Physical Lean source lines | 436,089 | 434,361 |
| Full generated source in bytes | 6,036,331,101 | 6,013,992,563 |

Savings are 2,860,776 squarings (0.391%), 1,728 lines and 22,338,538 bytes. The count includes the mathematical disproof and exact statement wrapper, excluding the separate circuit research and build tools. The remaining 6,923 cases already have local proofs by long computations. The open engineering problem is making those certificates small enough to submit. [Source inventory](source-stats.json) and [search statistics](stats.json).

## Why factorials helped

[Cheng](https://www.sciencedirect.com/science/article/pii/S0304397504004062) studied computing a multiple of a factorial using short programs. [Zhang’s 2026 preprint](https://arxiv.org/abs/2610.28338) reports an unconditional asymptotic existence bound for positive multiples, using genus-two Jacobians. [Page 3](https://arxiv.org/pdf/2610.28338#page=3) distinguishes existence from the bit cost of finding the program. A [follow-up](https://arxiv.org/abs/2610.36588) gives a stronger bound under a fixed zero-free strip assumption for the zeta function. These are the authors’ results. This experiment does not depend on their asymptotics.

The useful transfer was to make one integer C divisible by many primes, then supply their missing multiplicities by squaring. I used a genus-one construction based on the [elliptic curve method](https://flintlib.org/doc/algorithms/number-theory/ecm.html), with the [Suyama parametrization](https://github.com/sympy/sympy/blob/master/sympy/ntheory/ecm.py). Related work on [elliptic Fermat numbers, Theorem 4](https://arxiv.org/pdf/1708.03804#page=2) connects denominator divisibility to point order for repeated doubling when the modulus is coprime to 6 times the discriminant. The analogy explains the search. All divisibility conclusions here use direct arithmetic.

**The crucial distinction is which primes divide C.** Every prime through 83,868 divides C, yet it has much larger divisors as well. In this application the unexpected larger divisors do the work. For instance, 390,368,669,879 divides both C and 2^160512 − 5. A mere multiple of a factorial can contain the whole target even if the target is prime. For example 11 = 2^4 − 5 divides 11 × 10!. A proper GCD is sufficient, a GCD equal to the whole target is inconclusive, and a miss here gives no primality information.

## Exact circuit and certificate

Start from 1 and 2 and allow binary addition, subtraction and multiplication with reuse. The [optimized program](factorial-program.txt) takes 12,570 gates to produce C. Four more squarings give C^16. The gate file has 1,643 additions, 3,082 subtractions and 7,849 multiplications. Registers 0 and 1 are 1 and 2. Line l, starting at 1, writes register l + 1 with the indicated operation on two previous registers. Gate counts are mechanical counts of this file. [Expression.lean](Expression.lean) encodes the shared expression before the four squarings.

Lean proves that C^16 is positive, is available at depth 3,103, is divisible by 83,868! and is not divisible by 83,869!. C^8 fails at 83,868!, so four is the minimum number of successive squarings for this C. There is no claim of optimality among other programs.

* [Formula](Formula.lean) and [soundness](Sound.lean) connect signed integer evaluation to bounded modular arithmetic by induction on the expression.
* To compress verification, [emit.py](emit.py) suggests the integer R obtained by multiplying p^ceil(vₚ(83868!)/16) over primes p ≤ 83,868. The guess can be untrusted. [Evaluation](Evaluation.lean) proves C ≡ 0 mod R and C ≡ 66,767 mod 83,869. [Cutoff](Cutoff.lean) verifies 83,868! divides R^16 by binary splitting. Only the 177,112-bit R goes through the main circuit, saving a computation modulo the 1,250,745-bit factorial.
* [Edge checks](Edge.lean) include the obstruction 4409^19, which divides 83,868! and fails to divide C^8. [Verified](Verified.lean) assembles the results. [Collective](Collective.lean) separately proves D divides |C| and that all 31 indicated targets are composite.
* [An independent interpreter](cover.cpp) also ran the optimized file directly modulo 83,868!, giving the same cutoff in [direct.log](direct.log). The [support table](support.csv) records C modulo all 9,592 primes through 100,000. It misses 74 and covers the first 8,179, through the interval ending at 83,868. [program.json](program.json) describes the original circuit with a smaller 10,000 cutoff.

### How C was found

For Suyama parameter 6 use projective x coordinates (31³, 24³) and A₂₄ = −40131/(16 × 31³ × 24). Clear the denominator in every doubling. Let M = lcm(1,…,320). Start with the Z coordinate of [M]P. For each prime 320 < q ≤ 7,000 write q = 210i ± j with 0 < j ≤ 105. For the 603 distinct pairs multiply in

    X([210iM]P) Z([jM]P) − Z([210iM]P) X([jM]P).

The exact projective scaling matters. [slp.py](slp.py) specifies every operation. [optimize.py](optimize.py) shares repeated gates, removes unused gates and balances the final product. [circuit.cpp](circuit.cpp) evaluated the original expression modulo all 6,954 targets using 2^e ≡ 5. The run took about 628 seconds with nine workers. The 6,035 large modular multiplications per modulus exclude small constant scalings. Three hits came from the initial denominator and 28 required the product. No full GCDs occurred.

Independent checks compared 140 test moduli, verified each reported divisor directly, evaluated the expression modulo each divisor, and confirmed the same GCDs for C and C^16 on all 31 hits. [Replay checks](results.py) also recompute the split counts. The composite pool D was assembled after discovery. There is no known way in this experiment to construct a successful pool for all 6,923 residual targets without further factor discovery.

## Which compression strategies remain plausible

For N = 2^e − 5 put k = N − 1. A division-free integer circuit of depth d from 1 and 2 has absolute value at most 2^(2^d), even with shared gates. Three Lean consequences follow.

| Target for a nonzero output | Necessary depth |
|---|---:|
| Multiple of k!, e ≥ 5 | e − 2 + floor(log₂(e − 1)) |
| Divisible by every prime in (b,k], 16b ≤ k, e ≥ 11 | e |
| Divisible by every prime through 2^(e/2) − 1, e even and ≥ 22 | e/2 |

[Height](Height.lean) bounds factorials by a block of large factors. [PrimeBand](PrimeBand.lean) uses a central binomial coefficient to lower-bound the product of distinct primes. [Scope](Scope.lean) proves the square-root test. For e = 2s, s ≥ 3, N is composite exactly when gcd(N,(2^s−1)!) > 1. [PowerLift](PowerLift.lean) proves that any nonzero cover of primes through k gives a factorial multiple after h squarings whenever 2^h ≥ k.

These are bounds for integer outputs in the stated circuit model. They do not bound arbitrary modular algorithms, machine time, Lean lines, or the combined cost when different targets share work. Covering every prime through N − 1 already needs at least e layers, comparable to the original e modular squarings. A more promising goal is to hit one proper divisor per target without covering all the primes below it. This experiment proves feasibility for 31 targets and measures the limited gain on the full set.

## Verification and replay

The revised [disproof](replay/NewFinal.lean) covers 79,386 earlier divisor cases, 53 short cycles, 21 previous trace divisors, 31 shared-witness cases and 6,923 long witnesses. This totals 86,414 exponents. The [exact wrapper](replay/CheckOMA.lean) passed locally against statement blob b46dcf3d198154580e1affa955ce3db57ad8848d. The full join reused earlier compiled split and Fermat modules. The retained witness sources were compared with the generator. [Fresh smoke test](joint-smoke.log) rebuilt the covers, 16 splits and one Fermat witness. The [circuit and collective certificate](package-lean.log) were rebuilt separately from clean source. Only propext, Classical.choice and Quot.sound appeared in [axiom probes](joint-audit.log). A full fresh six-gigabyte rebuild was not run. The [Left to Solve page](https://lefttosolve.com/p/oeis-a234504) still lists the problem as open. This revision has not been submitted.

The archive contains generators, theorems and data, excluding compiled modules and generated long witnesses. Use Python 3.10 or later with assertions enabled, Lean and Mathlib 4.33.1 with the built packages on LEAN_PATH, and 64-bit GMP with C and C++17 compilers. Choose fresh output directories. The circuit check is self-contained apart from Python and the Lean environment.

```sh
python3 -B verify_circuit.py
python3 -B replay/rebuild.py --output smoke
python3 -B replay/rebuild.py --full --jobs 2 --output rebuilt --statement /path/to/statements/oeis-a234504.lean
```

The last command is resource-intensive. It verifies the full generated source digest and checks the wrapper when the original statement is supplied. To check the arithmetic externally, add the appropriate GMP include and library flags if necessary.

```sh
c++ -std=c++17 -O3 -pthread circuit.cpp -lgmp -o circuit
c++ -std=c++17 -O3 cover.cpp -lgmp -o cover
c++ -std=c++17 -O3 -pthread fullcheck.cpp -lgmp -o fullcheck
python3 -B slp.py
python3 -B optimize.py
./cover program.txt 100000 > checked.csv
cmp support.csv checked.csv
./cover factorial-program.txt 83868 factorial > direct-again.log
cmp direct.log direct-again.log
./fullcheck 83868
python3 -B results.py
python3 -B shared.py
cmp CurveBlock.lean replay/CurveBlock.lean
```

To redo the full search, run `./circuit 9 < shuffled.txt > repeat.txt` and compare numerically sorted rows against hits.txt. The worker order can vary.
