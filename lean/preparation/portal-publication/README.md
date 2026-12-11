# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hardin’s sixth-order recurrence conjecture for the first column of OEIS A235319

## Original statement

    For each positive integer $n$, let $a(n)$ be the number of $(n+1)\times 2$ arrays with entries in $\{0,1,\ldots,6\}$ such that the absolute difference between the two diagonal sums in every contiguous $2\times 2$ block is $7$.
    
    Does the recurrence
    $$
    a(n)=28a(n-2)-252a(n-4)+720a(n-6)
    $$
    hold for every integer $n\ge 7$?

## Source or original work

    R. H. Hardin, OEIS A235319, first-column entry in the Formula section.

## Definitions and assumptions

    Each array is counted with its given row and column indices. The recurrence is an equality in $\mathbb{Z}$.
