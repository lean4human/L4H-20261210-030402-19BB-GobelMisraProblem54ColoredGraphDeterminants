# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Göbel–Misra Problem 5.4 on Equal Concentration Determinants of Colored Graphs

## Original statement

    What structural and coloring conditions characterize the equality $\det(K_{G_1})=\det(K_{G_2})$?
    
    The Lean target asks for the following criterion in terms of spanning subgraphs. For a graph $G$ on $n$ vertices, take each subset of $E_G$ whose spanning subgraph $S$ has only isolated vertices, single-edge components and simple cycles. Write $c(S)$ for its number of connected components and $r(S)$ for its number of cycle components. Assign one occurrence of its vertex color to each isolated vertex, two occurrences of its edge color to each single-edge component, and one occurrence of its edge color to each edge on a cycle. The resulting multiplicities give the color exponent profile $\alpha_S$.
    
    For each assignment $\alpha$ of nonnegative exponents to the colors, let
    
    $$
    W_G(\alpha)=\sum_{S:\,\alpha_S=\alpha}(-1)^{n-c(S)}\,2^{r(S)}.
    $$
    
    Show that for every pair of graphs as above,
    
    $$
    \det(K_{G_1})=\det(K_{G_2})
    \quad\Longleftrightarrow\quad
    W_{G_1}(\alpha)=W_{G_2}(\alpha)\quad\text{for every }\alpha.
    $$

## Source or original work

    Hannah Göbel and Pratik Misra, “Linear Relations of Colored Gaussian Cycles,” arXiv:2506.23936v1 (30 June 2025). §5, printed p. 27, Problem 5.4, immediately after Conjecture 5.3.

## Definitions and assumptions

    Let $G_1$ and $G_2$ be arbitrary finite undirected graphs. The paper represents each vertex by a diagonal loop. Between distinct vertices there is at most one edge. Fix common disjoint palettes $C_V$ and $C_E$ for vertex and edge colors, respectively. Write $v_G(i)$ for a vertex color and $e_G(\{i,j\})$ for an edge color. Colors may repeat and either graph may use a subset of each palette.
    
    Use independent variables $x_a$ for $a\in C_V$ and $y_b$ for $b\in C_E$ in a common polynomial ring over $\mathbb{Z}$. Write $E_G$ for the set of edges between distinct vertices. The generic concentration matrix $K_G$ has entries
    
    $$
    (K_G)_{ij}=
    \begin{cases}
    x_{v_G(i)} & i=j,\\
    y_{e_G(\{i,j\})} & i\ne j,\ \{i,j\}\in E_G,\\
    0 & i\ne j,\ \{i,j\}\notin E_G.
    \end{cases}
    $$
    
    Compare determinants as polynomials in these variables. The two graph orders are independent. The empty graph has determinant $1$.
