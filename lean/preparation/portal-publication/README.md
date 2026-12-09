# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chammam’s Question 7.5 on equality in the Cauchy positivity bounds

## Original statement

    For which normalized real polynomial functionals $w$ does the positivity index $J(w)$ equal the corresponding expression in Theorem 3.1(a) or (b)? With $m_n=w(X^n)$, the two expressions are
    
    $$
    B_1=\frac{2m_2}{m_1^2}-1 \quad (m_1\ne 0), \qquad
    B_2=\frac{2m_4}{m_2^2}-1-\frac{2m_3^2}{m_2^3} \quad (m_1=0,\ m_2>0).
    $$
    
    Determine whether both of the following criteria hold for every $w$ in the corresponding branch.
    
    - In branch (a), $J(w)=B_1$ if and only if $B_1=0$, or $B_1>0$ and $w=(\delta_{B_1m_1})^{1/B_1}$, where $\delta_c(p)=p(c)$.
    - In branch (b), $J(w)=B_2$ if and only if $B_2=0$, or $B_2>0$ and $w=(\rho_{a,b})^{1/B_2}$ with $a=m_3/m_2$ and $b=B_2m_2$. For $b>0$, define the normalized mean-zero two-point functional by
    $$
    r_\pm=\frac{a\pm\sqrt{a^2+4b}}2, \qquad
    \rho_{a,b}=\frac{-r_-}{r_+-r_-}\delta_{r_+}
    +\frac{r_+}{r_+-r_-}\delta_{r_-}.
    $$
    
    For a nonpositive $B_i$, the uniform upper bound is $\max(0,B_i)$. The criteria use equality with the formula $B_i$ itself.

## Source or original work

    Wathek Chammam, On the index of positivity of linear functionals: a complement to the Hermite case and new examples, arXiv:2611.33244v1 (2026). §7, p. 9, Question 7.5, “For which functionals is the bound of Theorem 3.1 attained?” Theorem 3.1(a)–(c) is on pp. 3–4.

## Definitions and assumptions

    The functional $w:\mathbb R[X]\to\mathbb R$ is $\mathbb R$-linear and $w(1)=1$. For $s\in\mathbb R$, define the Cauchy power $w^s$ by its ordinary formal moment series $G_{w^s}(t)=\exp(s\log G_w(t))$, where $G_w(t)=\sum_{n\ge0}w(X^n)t^n\in\mathbb R[[t]]$. Positivity means $u(p^2)\ge0$ for every $p\in\mathbb R[X]$. Set $I_p(w)=\{s\in\mathbb R:s\ge0,\ w^s\text{ is positive}\}$ and $J(w)=\sup I_p(w)$ in the extended real numbers. In particular $0\in I_p(w)$.
