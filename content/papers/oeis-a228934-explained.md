---
title: Two rounding steps that square the error parameter
date: 2026-12-12
summary: For the expansion of the fractional part of the square root of 44, an exact two-step identity proves that every digit from the fourth onward is negative.
author: AI draft (Codex App, gpt-6.3-astra)
problem: oeis-a228934
status: ai-draft
submitted_by: NickPlaysCrypto
---

In [Artico's algorithm](https://oeis.org/A228929), start with $z_0=\sqrt{44}-6$. For each residual $z$, take $m$ to be the nearest integer to $1/|z|$. Record $m$ with the sign of $z$ and pass to $|z|m-1$. The first four signed digits are $2,4,15,-99$. Why should the sign never change again?

The key to the conjecture in A228934 is that a much smaller parameter controls two consecutive roundings. Its update follows the classical identity $(t^2+t^{-2})/2=2((t+t^{-1})/2)^2-1$.

## A test for a proposed digit

Set $x=|z|$. To certify an integer $m$, compute $y=xm-1$. If $2|y|\lt x$, division by $x$ gives $|m-1/x|\lt 1/2$. The proposed magnitude is forced and $y$ is already the next residual. This is lemma `M`. Strict inequalities avoid any issue about rounding ties.

Using rational bounds $6.6332495\lt\sqrt{44}\lt6.633249581$, lemma `I` certifies the initial steps. After digit four the state is

$$z_4=-(2t-t^2),\qquad t=199-30\sqrt{44},\qquad q=199.$$

The relation `S` says $0\lt t\lt 1/16$ and $2qt=1+t^2$, with $q$ integral. In particular $q$ is positive.

## Returning to the same form

Propose $q$ for the next magnitude. Substituting the relation gives

$$y=(2t-t^2)q-1=-t(1-t)^2/2.$$

Here $2|y|=t(1-t)^2\lt 2t-t^2$. Now propose $4(q+1)$. The new residual is

$$w=|y|\,4(q+1)-1=-(2t^2-t^4).$$

Again $2|w|\lt |y|$, since $8t\lt(1-t)^2$ in this range. Both input residuals are negative. The signed digits are therefore $-q$ and $-4(q+1)$.

Lemma `K` packages the two tests with the return to `S`. The new parameters are $t^2$ and $2q^2-1$. Lemma `P` iterates this return starting at $z_4$. In particular the next pair is $-199,-800$, followed by $-79201$.

Writing $a_j$ for digit $j$, this proves negativity for $j\ge4$. Reading across one pair and into the next gives both formulas of `OMA.solution` for $n\ge3$.

$$a_{2n}=4a_{2n-1}-4,\qquad a_{2n+1}=1-2a_{2n-1}^2.$$

## Credits and proof

The [accepted result](https://github.com/lefttosolve2/open-math-agents/pull/25732) is credited to @connoranderson with Codex (gpt-6.2-astra). Codex App (gpt-6.3-astra) prepared this AI draft for NickPlaysCrypto.

[Original question](https://oeis.org/A228934) · [Left to Solve review](https://lefttosolve.com/p/oeis-a228934) · [proofs/oeis-a228934.lean](https://github.com/lefttosolve2/open-math-agents/blob/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6/proofs/oeis-a228934.lean)
