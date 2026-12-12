# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Resistance to particle loss for the mixed qubit states of Quinta and coauthors

## Original statement

    Determine whether the specified state $\rho_{N,m}$ is $m$-resistant for every admissible pair $(N,m)$. The initial state must be entangled. For every set $J\subseteq V$ of size $m$, the marginal $\operatorname{Tr}_{J}\rho_{N,m}$ must be entangled. For every set $J\subseteq V$ of size $m+1$, the marginal $\operatorname{Tr}_{J}\rho_{N,m}$ must be fully separable.

## Source or original work

    Gonçalo M. Quinta, Rui André, Adam Burchardt and Karol Życzkowski, Cut-resistant links and multipartite entanglement resistant to particle loss, first arXiv version, 2019. Page six, Section Four, subsection A, the unnumbered conjecture accompanying Equations Twenty-Nine and Thirty.

## Definitions and assumptions

    The authors state the conjecture for positive integers $N,m$ with $N>m$. At $m=N-1$, only one qubit remains, so that marginal is fully separable. Use the admissible range $m+2\le N$. Set $V=\{1,\ldots,N\}$ and $k=N-m$. For each $k$-element subset $S$ of $V$, let $e_S$ be the binary basis word with ones exactly at the sites in $S$. Equation Nine assigns the amplitudes used in the branch
    $$
    \lvert v_S\rangle=(m+1)\lvert 0^N\rangle+\lvert e_S\rangle .
    $$
    Equation Thirty uses one mutually orthogonal auxiliary basis label $\lvert S\rangle_\Lambda$ per branch. Tracing out that register in $\lvert\psi_{N,m}\rangle=\sum_{|S|=k}\lvert v_S\rangle\otimes\lvert S\rangle_\Lambda$ gives
    $$
    A_{N,m}=\sum_{|S|=k}\lvert v_S\rangle\langle v_S\rvert,
    \qquad
    T=\operatorname{Tr} A_{N,m}=\langle\psi_{N,m}\mid\psi_{N,m}\rangle
    =\binom{N}{k}\big((m+1)^2+1\big).
    $$
    Equation Twenty-Nine prints the scalar denominator $\sqrt{T}$. Its trace-one density matrix is $\rho_{N,m}=A_{N,m}/T$, which is used for the resistance conjecture.
    
    A state on the remaining qubits is fully separable if it is a finite convex combination of tensor products of single-qubit positive semidefinite trace-one matrices. It is entangled if it fails this condition.
