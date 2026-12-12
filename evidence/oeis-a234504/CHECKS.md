# Verification record

The local Lean 4.33.1 check on 12 December 2026 established the standalone theorem and the exact Left to Solve wrapper. The checks used Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` and statement blob `b46dcf3d198154580e1affa955ce3db57ad8848d`.

```text
'Sun.allSplits' depends on axioms: [propext, Quot.sound]
'Sun.allFactors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sun.allFermat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sun.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 9,768 Fermat modules compiled. The generator matched the 9,987 Lean source files used for the check, including the wrapper and excluding the upstream statement. The digest in `proof.sha256` is SHA-256 over the sorted lines of a SHA-256 manifest, one line per source with two spaces between digest and filename. The first run used batches and resumed after an interruption. A clean smoke test also checked the compact replay driver. The full proof was checked in the original batches.

The proof concerns the counterexample at 232,185. It does not assert minimality, publication priority or acceptance by the site.
