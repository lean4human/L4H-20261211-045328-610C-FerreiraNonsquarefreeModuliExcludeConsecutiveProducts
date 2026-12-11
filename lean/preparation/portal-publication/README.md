# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rui Ferreira’s conjecture on products of consecutive integers in OEIS A399232

## Original statement

    For each integer $n\ge 1$, set $m=2n+1$ and define
    $$
    a(n)=\sum_{k=1}^{4n+2}\bigl(k^{4n+1}\bmod m\bigr).
    $$
    Ferreira’s conjecture states that if $m$ is not squarefree, then
    $$
    a(n)\ne x(x-1)\qquad\text{for every positive integer }x.
    $$

## Source or original work

    Rui Ferreira, OEIS entry A399232, revision 23 dated September 1, 2026. The conjecture appears in the final clause of the second comment. The name and offset fields give the sequence definition and starting index.

## Definitions and assumptions

    The summation includes both endpoints and uses least nonnegative remainders. The odd modulus $m$ belongs to OEIS A053850 exactly when it is divisible by the square of a prime. The phrase “any positive x” is read in the integer sequence context as ranging over positive integers.
