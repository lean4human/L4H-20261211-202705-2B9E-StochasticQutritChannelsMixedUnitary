# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is every stochastic qutrit channel mixed unitary?

## Original statement

    Does every stochastic qutrit channel $\Phi\colon M_3(\mathbb C)\to M_3(\mathbb C)$ admit a finite mixed-unitary representation?

## Source or original work

    Matthew A. Graydon, Joshua Skanes-Norman, and Joel J. Wallman, Designing Stochastic Channels, arXiv:2201.07156v1 (2022). Section Five, page five, second open question in the concluding paragraph that begins on page four. The definitions appear in Section Two, page two, including equations two and eleven.

## Definitions and assumptions

    A stochastic qutrit channel is a complex-linear map $\Phi\colon M_3(\mathbb C)\to M_3(\mathbb C)$ that is completely positive and trace preserving. For every positive integer $n$, $\Phi\otimes\mathrm{id}_{M_n(\mathbb C)}$ must send positive semidefinite matrices to positive semidefinite matrices. Trace preservation requires $\operatorname{Tr}(\Phi(X))=\operatorname{Tr}(X)$ for every $X\in M_3(\mathbb C)$. Let $v=\operatorname{col}(I_3)$ be the column stacking of the identity matrix. The normalized Choi state is
    $$J(\Phi)=\tfrac13(\Phi\otimes\mathrm{id}_{M_3(\mathbb C)})(vv^\dagger).$$
    Stochasticity requires $J(\Phi)v=\lambda v$ for some real $\lambda$ with $0<\lambda\le1$.
    
    A mixed-unitary representation consists of a positive integer $m$, real weights $p_i\ge0$ with $\sum_{i=1}^m p_i=1$, and unitary matrices $U_i\in M_3(\mathbb C)$ for $i=1,\ldots,m$, satisfying
    $$\Phi(X)=\sum_{i=1}^m p_i U_i X U_i^\dagger\qquad\text{for every }X\in M_3(\mathbb C).$$

## Source attribution

Authors: Matthew A. Graydon, Joshua Skanes-Norman, Joel J. Wallman

Location: Section Five, page five, second open question in the concluding paragraph that begins on page four.

Graydon, Skanes-Norman, and Wallman pose the question in Section Five and define the channel classes in Section Two. The fixed TrureTuring proof answers the separate qutrit unitality question in Section Two with a stochastic qutrit channel that fails to preserve the identity. That channel also refutes the Section Five assertion because every mixed-unitary channel preserves the identity, as noted in Section Two.

Previous manuscript commit: `d0832241636acf6c170a48db860d48782d3804d5`

## 中文题名

每个随机三能级量子信道都是混合酉信道吗？

## 中文题面

每个随机三能级量子信道 $\Phi\colon M_3(\mathbb C)\to M_3(\mathbb C)$ 是否都存在有限的混合酉表示？
