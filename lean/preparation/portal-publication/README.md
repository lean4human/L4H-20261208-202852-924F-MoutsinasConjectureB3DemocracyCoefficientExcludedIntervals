# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Moutsinas et al. Conjecture B.3 on excluded intervals for democracy coefficients

## Original statement

    Let $G$ satisfy the assumptions below and let $A=(a_{ij})$ be its adjacency matrix, with rows indexed by sources and columns by destinations. Write $d_j=\sum_i a_{ij}$ and $M=(\operatorname{diag}(d)-A)^{\mathsf T}$. The forward level vector $g$ minimizes $\|Mx-d\|_2$ and has least Euclidean norm among those minimizers. Define
    $$
    \eta_f(G)=1-\frac{1}{m}\sum_{i\to j}(g_j-g_i),
    \qquad \eta_b(G)=\eta_f(G^{\mathsf T}),
    $$
    where $G^{\mathsf T}$ reverses every arc. Does each of $\eta_f(G)$ and $\eta_b(G)$ lie outside
    $$
    (0,2/m)\cup(2/m,3/m)
    $$
    for every such $G$? Both intervals are open.

## Source or original work

    Giannis Moutsinas, Choudhry Shuaib, Weisi Guo, Stephen Jarvis, Graph Hierarchy: A novel approach to understanding hierarchical structures in complex networks, arXiv:1908.04358v4 (7 October 2020). Appendix B, printed p. 22, Conjecture B.3, first sentence and its displayed formula. The graph convention is in §2, and Definitions 3.1 and 3.2 are on pp. 6 and 8.

## Definitions and assumptions

    $G$ is a finite unweighted simple directed graph with $m>0$ arcs. It may be disconnected and may contain both arcs of an opposite pair. Thus $a_{ij}\in\{0,1\}$, $a_{ii}=0$, and $m=\sum_{i,j}a_{ij}$. The positive arc count defines the edge mean and the interval endpoints.
