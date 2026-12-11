# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mathar’s conjecture on non-bonding domino packing on even-sided boards

## Original statement

    Let $D(r,c,d)$ be the number of legal placements of exactly $d$ dominoes on an $r\times c$ board. Define the maximum number of dominoes that can be placed by
    $$\bar d(r,c)=\max\{d\in\mathbb{Z}_{\ge 0}:D(r,c,d)>0\}.$$
    Show that for every pair of nonnegative even integers $r$ and $c$,
    $$\bar d(r,c)=\frac{rc}{4}.$$

## Source or original work

    Richard J. Mathar. Bivariate Generating Functions Enumerating Non-Bonding Dominoes on Rectangular Boards. Preprint, 2024. Section Three, page twelve, Conjecture Three. For the definitions, see Definition One on page one and Definition Two and Equation Four on page two.

## Definitions and assumptions

    The cells are indexed by integer pairs $(i,j)$ with $0\le i<r$ and $0\le j<c$. The Manhattan distance between $(i,j)$ and $(i',j')$ is $|i-i'|+|j-j'|$. A domino is an unordered pair of board cells at Manhattan distance one. A legal placement is a set of dominoes in which each cell of one domino is at Manhattan distance at least two from each cell of every other domino. Contact at a corner is allowed. The empty placement is legal.
