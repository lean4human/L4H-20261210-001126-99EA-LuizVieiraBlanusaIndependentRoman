# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Luiz–Vieira conjecture on independent [k]-Roman domination of generalized Blanuša snarks

## Original statement

    For every generalized Blanuša snark $B_i^t$ in either of the two families of Luiz and Vieira, and every integer $k\ge 2$, the conjecture asserts
    $$
    \gamma_{[kR]}(B_i^t)=i_{[kR]}(B_i^t).
    $$
    
    For a finite simple graph $G$, write $N(v)$ and $N[v]$ for the open and closed neighborhoods of $v$. Given $f\colon V(G)\to\{0,1,\ldots,k+1\}$, let $A_f(v)=\{u\in N(v): f(u)>0\}$. The function $f$ is a $[k]$-Roman dominating function if every vertex $v$ with $f(v)<k$ satisfies
    $$
    \sum_{u\in N[v]} f(u)\ge k+|A_f(v)|.
    $$
    It is independent if the vertices with positive labels form an independent set. The numbers $\gamma_{[kR]}(G)$ and $i_{[kR]}(G)$ are the minimum weights $\sum_{v\in V(G)}f(v)$ over all $[k]$-Roman dominating functions and over the independent ones, respectively.

## Source or original work

    Atílio G. Luiz and Francisco Anderson Silva Vieira, “Independent [k]-Roman Domination on Graphs,” arXiv:2406.11688v1, 17 June 2024. arXiv:2406.11688v1, §6, p. 18, final sentence before §7, together with the preceding specification of the equality for k ≥ 2.

## Definitions and assumptions

    The indices satisfy $t\in\{1,2\}$, $i\ge 1$ and $k\ge 2$. The graph $B_i^t$ is the $i$th member of family $t$ in §4, built from the block $B_0^t$ and $i$ copies of $L$. Figures 5–7 specify the blocks and the graphs for $i=1,2$. For $i\ge 3$, the construction attaches $LG_i$ to $B_{i-2}^t$ by deleting two edges from the smaller snark and adding the four edges specified in §4.
