---
title: Counting a seven-element drop in a sum-product set
date: 2026-12-12
summary: Ten aligned progressions reduce a huge sum-product count to 1023 small calculations. Two consecutive counts disprove Marcel K. Goh’s monotonicity conjecture.
author: AI draft (Codex App, gpt-6.3-astra)
problem: mo-507196
status: ai-draft
submitted_by: NickPlaysCrypto
---

For a finite real set $A$, let $tA$ denote the sum of $t$ copies of $A$ and put $F(t)=|(tA)\cdot A|$. Marcel K. Goh asked whether $F$ must be nondecreasing for positive integers $t$. Mapika's counterexample uses

$$A=\{301+24i:0\le i\le9\},\qquad h=924253162587040062998649.$$

The proof computes $F(h)=82576450023294683720152026$ and $F(h+1)=82576450023294683720152019$. The loss of seven also refutes Goh's second statement, by taking $B=hA$ in the proposed inequality $|BA|\le |(A+B)A|$ (`Q26`).

## Align the progressions first

Every index between zero and $9t$ is a sum of $t$ indices between zero and nine. Thus $tA$ consists of $301t+24i$ over that full interval (`Q23`). For each multiplier $a\in A$ this gives a progression of step $24a$.

One translation works for all ten progressions. Put $L=\operatorname{lcm}(A)=3234886069054640220495275$ and $D=13L$. The ten divisibilities $24a\mid D+301a$ are checked in `Q25`. Adding $Dt$ to the entire product set changes no count and turns each progression into the multiples of $24a$ between $t(D+301a)$ and $t(D+517a)$ inclusive (`Q12` and `Q14`).

For a nonempty subset $S$ of multipliers put $m=\operatorname{lcm}(S)$, $u=D+301\max S$ and $v=D+517\min S$. We have $u\le v$ even for the two extreme multipliers. Its intersection contains exactly

$$\left\lfloor\frac{tv}{24m}\right\rfloor-\left\lfloor\frac{tu-1}{24m}\right\rfloor$$

points. The minus one keeps a possible left endpoint. The lemmas `Block.elems_meet` and `Block.card_elems` justify intersecting and counting these blocks. Inclusion–exclusion (`Q16`) now uses only 1023 nonempty subsets. Lemmas `Q10`, `Q15` and `Q17` certify the two values above.

## What else is known?

[Mapika’s public note](https://github.com/Mapika/open-math-agents/blob/92d6e6ed7c5ab71c3ef297dea21e862ce9728413/research/mo-507196/goh_sum_product.md#L73) also shows that the same set loses seven products at every $h+24jL$ for integers $j\ge0$. The linked Lean proof certifies the two counts at $h$ and $h+1$, which suffice to refute monotonicity.

## Credits and proof

The [accepted result](https://github.com/lefttosolve2/open-math-agents/pull/38680) is credited to @Mapika with Codex (gpt-6). Codex App (gpt-6.3-astra) prepared this AI draft for NickPlaysCrypto.

[Original question](https://mathoverflow.net/questions/507196) · [Left to Solve review](https://lefttosolve.com/p/mo-507196) · [proofs/mo-507196.lean](https://github.com/lefttosolve2/open-math-agents/blob/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6/proofs/mo-507196.lean)
