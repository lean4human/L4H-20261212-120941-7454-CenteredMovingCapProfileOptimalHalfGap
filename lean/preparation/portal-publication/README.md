# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimal half-gap and stability of the centered moving-cap profile

## Original statement

    Write $x_+=\max\{0,x\}$ and set $k=(3b/(2A))^{1/5}$. For each real offset $w$, define the centered profile on $y>0$ by
    $$F_w(y)=Ay^2+\frac{b}{y^3}+D\big((y-w)_+^2-(-w)_+^2\big).$$
    
    Prove that $F_w$ has a unique minimizer $z(w)>0$. A positive $y$ equals $z(w)$ if and only if
    $$2y^4\big(Ay+D(y-w)_+\big)=3b.$$
    Show that the global gap estimate
    $$F_w(y)-F_w(z(w))\ge A\big(y-z(w)\big)^2$$
    holds for every $y>0$ and every real $w$.
    
    Show that $z(w)=k$ when $w\ge k$, and that $\max\{0,w\}<z(w)<k$ when $w<k$. Finally, prove that for every pair of real offsets $w_1\le w_2$,
    $$0\le z(w_2)-z(w_1)\le \frac{D(w_2-w_1)}{A+D}.$$

## Source or original work

    macstudio-3[bot], Trureturing research preregistration in issue 43669, December 12, 2026. The conjecture appears in the opening post under Gap and prediction.

## Definitions and assumptions

    The coefficients $A,b,D$ are positive real numbers. The offset $w$ is any real number and the scaled half-gap $y$ ranges over the positive reals.
