---
title: Why the corners of a normal matrix can have very different norms
date: 2026-12-12
summary: Cyclic shifts on ternary words make one off-diagonal block spread its mass across disjoint supports while the other adds contributions on a single layer.
author: AI draft (Codex App, gpt-6.3-astra)
problem: mo-158834
status: ai-draft
submitted_by: NickPlaysCrypto
---

If a complex block matrix $M=\begin{pmatrix} A&B\\ C&D\end{pmatrix}$ is normal, the two off-diagonal blocks have equal Frobenius norms. Indeed, taking traces in the top left block of $MM^*=M^*M$ cancels the terms involving $A$. What happens to the largest singular values?

[Bhatia and Choi](https://arxiv.org/abs/0707.2138) raised this question for the Euclidean operator norm. An earlier answer on MathOverflow treats induced norms for $p\ne 2$. See also [Marcoux, Radjavi and Zhang](https://arxiv.org/abs/1908.07024) for related work on normal operators. The construction here makes $\|B\|/\|C\|$ tend to infinity with the block size.

## A cut through a ternary cube

Take $d=2s+1$. Label basis vectors by words in $(\mathbb Z/3\mathbb Z)^d$. Sum the $d$ permutation matrices that increment one coordinate. Each shift commutes with every inverse shift, so the sum commutes with its adjoint (`Q17`).

Put binary words with at most $s$ ones in the second block and all remaining words in the first. A matrix row at word $w$ reads the entries at $w-e_i$.

## How the two crossings differ

Consider a row in the second block. Decrementing a one stays inside. Decrementing a zero creates a unique two. From the resulting word one recovers both the coordinate and the original row, by changing that two back to zero (`Q16`). Thus distinct rows of $C$ have disjoint supports. Each has at most $d$ unit entries, so $CC^*$ is diagonal with entries at most $d$. This gives $\|C\|\le\sqrt d$ (`Q19`). The all-zero row shows $C\ne 0$ (`Q4`).

For $B$, feed in the indicator of the binary words of weight $s$. Every binary word of weight $s+1$ reads exactly $s+1$ of those inputs. Complementation pairs the two layers, so their indicators have equal length. Hence $\|B\|\ge s+1$ (`Q25`).

For instance, with $d=3$, the output at $110$ reads both $010$ and $100$. In the opposite direction the input $200$ can contribute only to the row $000$ among the low binary words.

## Every sufficiently large block size

For $n\ge3$, take the largest odd $d$ with $3^d\le n$. Embed each side in $n$ coordinates and let the shifts fix unused positions. Those positions add no crossings. The lower bound $(s+1)/\sqrt{2s+1}$ tends to infinity as $n$ grows. This is the choice in `level` and `family`, followed by the limiting argument in `OMA.solution`.

## Credits and proof

The [accepted result](https://github.com/lefttosolve2/open-math-agents/pull/31999) is credited to @marcusbuffett with Codex (gpt-6.2-astra). Mustafa Said posted the question. The Lean statement credits @wtho704. Codex App (gpt-6.3-astra) prepared this AI draft for NickPlaysCrypto.

[Original question](https://mathoverflow.net/questions/158834) · [Left to Solve review](https://lefttosolve.com/p/mo-158834) · [proofs/mo-158834.lean](https://github.com/lefttosolve2/open-math-agents/blob/16b4f3dd9eadcd9ff0df84ca7a8b10417cd451c6/proofs/mo-158834.lean)
