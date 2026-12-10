# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s divisibility-by-five conjecture at multiples of four in OEIS A380056

## Original statement

    Let $a(n)$ be the integer sequence OEIS A380056 with exponential generating function
    $$\sum_{n\ge 1} a(n)\frac{x^n}{n!}=\frac{e^x-1}{\cos(2x)}.$$
    Paul D. Hanna conjectured that
    $$5\mid a(4n)\qquad\text{for every integer }n\ge 1.$$

## Source or original work

    Paul D. Hanna, The On-Line Encyclopedia of Integer Sequences, A380056 (2025), COMMENTS, second conjecture, and FORMULA, (1) and (3.b).

## Definitions and assumptions

    The Lean target uses the even terms in FORMULA (3.b). Let $E(r)$ be the Euler secant numbers (OEIS A000364), defined by $\sec(x)=\sum_{r\ge 0} E(r)x^{2r}/(2r)!$. The equality $\cos(x)\sec(x)=1$ gives $E(0)=1$ and
    $$\sum_{j=0}^{r}(-1)^j\binom{2r}{2j}E(r-j)=0 \qquad (r\ge 1).$$
    The recurrence specifies each positive-index value because the term with $j=0$ is $E(r)$. The even terms of $a$ are given by
    $$a(2m)=\sum_{k=1}^{m}\binom{2m}{2k}E(m-k)\,4^{m-k}\qquad (m\ge 1).$$
    Only these even terms enter the conjecture.
