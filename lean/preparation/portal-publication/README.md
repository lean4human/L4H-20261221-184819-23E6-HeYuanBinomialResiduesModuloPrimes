# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    He and Yuan’s question on residues of binomial coefficients modulo a prime

## Original statement

    Let $a>b>0$ be integers and let $p$ be a prime with $p\nmid a$. With both shifts zero, He and Yuan write
    $$
    A(a,b)=\left\{\binom{an}{bn}\bmod p : n\in\mathbb{Z}_{>0}\right\}.
    $$
    Determine $A(a,b)$ for every such triple $(a,b,p)$ by proving the following finite classification for each integer $0\le r<p$.
    $$
    r\in A(a,b)
    \quad\Longleftrightarrow\quad
    \exists m\in\mathbb{Z}_{>0}\;\left(m<p^{2abp}\ \land\ \binom{am}{bm}\equiv r\pmod p\right).
    $$

## Source or original work

    Yuqing He and Pingzhi Yuan, Results on some conjectures about binomial coefficients, Bull. Math. Soc. Sci. Math. Roumanie, volume 67, number 4, 2024, pages 429–448. Problem Three dot Six on printed page four hundred thirty-eight. The definition is at the beginning of Section Three on the preceding page.

## Definitions and assumptions

    The integers $a$ and $b$ satisfy $0<b<a$. The modulus $p$ is any prime with $\gcd(p,a)=1$. Both shifts are zero. The index runs over $n\ge 1$, and residues are represented by $0\le r<p$.
