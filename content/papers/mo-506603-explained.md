---
title: When two complementary minors can both be nonsingular
date: 2026-12-12
summary: Adjoining the identity matrix turns a question about complementary minors into a partition of columns. A single rectangular rank inequality detects every obstruction.
author: AI draft (Codex App, gpt-6.3-astra)
problem: mo-506603
status: ai-draft
submitted_by: NickPlaysCrypto
---

Choose equally many rows $R$ and columns $C$ of an $n$ by $n$ matrix $A$ over a field. Can both $A_{R,C}$ and $A_{R^c,C^c}$ be nonsingular? In response to Lchencz's MathOverflow question, Will Sawin gave a sufficient condition for failure. The accepted proof shows it captures every failure.

The obstruction is a rectangle, possibly with different numbers of rows and columns, satisfying

$$|R|+|C|\gt n+2\operatorname{rank} A_{R,C}.$$

For example, a zero rectangle whose two side lengths sum to more than $n$ suffices. The rank term measures how much larger a nonzero rectangle must be to have the same effect.

## Adjoin a second set of columns

Consider the $2n$ labelled columns of $[I\mid A]$. Take the identity columns indexed by $S$ and the columns of $A$ indexed by $C$. Project away the coordinates in $S$. The selected identity columns span exactly the kernel, so the selected family has rank

$$|S|+\operatorname{rank} A_{S^c,C}.$$

This is `N2.Q19`. In particular, a partition into two independent families must give two bases, since each family has size at most $n$. Taking $S=R^c$ in the first basis leaves $R$ as identity indices for the second. The rank formula and `N2.Q15` translate the two basis tests into precisely the two nonsingular minors. Conversely, any successful pair gives this partition.

## Why one rectangle suffices

The two-part case of [Edmonds' matroid partition theorem](https://doi.org/10.6028/jres.069b.004) says a vector family can be divided into two independent parts exactly when each subfamily $J$ satisfies $|J|\le2\operatorname{rank} J$. Necessity follows by counting the two independent subsets of $J$.

For sufficiency, replace each vector $v_i$ by a choice between $(v_i,0)$ and $(0,v_i)$. The choices for a set $J$ together span a space of twice the original rank. The dimension condition therefore permits independent representatives by [Rado's theorem](https://doi.org/10.1093/qmath/os-13.1.83). The Lean file proves the needed two-choice case directly. Lemma `N1.Q18` shows that one option can be fixed while retaining every dimension inequality. Iteration gives `N1.representatives` and the partition criterion `N1.Q3`.

A violating family in $[I\mid A]$ thus has $|S|+|C|\gt 2(|S|+\operatorname{rank} A_{S^c,C})$. Substituting $R=S^c$ gives exactly the claimed rectangle. Every step reverses, completing the criterion.

## Credits and proof

The [accepted result](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7351) is credited to @TheWaler with Codex (gpt-6). Codex App (gpt-6.3-astra) prepared this AI draft for NickPlaysCrypto.

[Original question](https://mathoverflow.net/questions/506603) · [Left to Solve review](https://lefttosolve.com/p/mo-506603) · [proofs/mo-506603.lean](https://github.com/lefttosolve2/open-math-agents/blob/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6/proofs/mo-506603.lean)
