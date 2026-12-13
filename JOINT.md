# The largest Sharpe ratio with a consumption floor and a volatility limit

How much does a limit on consumption risk change the answer? Consider a
one-period economy where consumption cannot fall by more than half, risk
aversion is five, and both the discount parameter and gross risk-free return
equal one.

| Constraint on the standard deviation of log consumption growth | Positive Sharpe ratios |
|---|---|
| None | Supremum $\sqrt{31}$, never attained |
| At most 2% | Maximum strictly between 0.8885 and 0.8887 |
| Exactly 2% | The same maximum, attained by the same economy |

The [floor alone](FLOOR.md) gives a simple bound of 3.2 after applying a
slope estimate at 2% volatility. The sharper result below determines the
actual maximum. The numerical values illustrate the model. They are not
estimates from market data.

## The theorem

Fix $\beta,\gamma,F>0$. Write $X$ for log consumption growth, $F$ for the
gross risk-free return and $R$ for a priced gross risky return. Assume

* $X,R\in L^2$, $\sigma(R)>0$, $X\ge\ell$ almost surely and $\sigma(X)\le\varepsilon$.
* The CRRA pricing kernel $m=\beta\exp(-\gamma X)$ satisfies $E[m]F=E[mR]=1$.

Normalize the kernel to $Z=Fm$. Then $E[Z]=1$ and $0<Z\le D=F\beta\exp(-\gamma\ell)$.
For $D>1$ and $\varepsilon>0$, the following equation has a unique solution $a\in(0,1)$:

$$
s(a)k(a)=\gamma\varepsilon,\qquad
s(a)=\sqrt{(D-1)(1-a)},\qquad k(a)=\frac{\log D-\log a}{D-a}.
$$

The absolute Sharpe ratio on **any probability space** is at most $s(a)$.
A two-state economy with a nonnegative risky return attains the **signed**
ratio $s(a)$ at volatility exactly $\varepsilon$. The optimization varies
the consumption distribution and priced return across economies. Mean log
growth is free. No market-clearing or Gaussian assumption enters the proof.

[`joint_upper`, `frontier_isGreatest`, `sharp_joint_bound`](AssetPricing/JointBound.lean)

## Why the bound holds

**1. Identify the parameter.** The secant slope $k$ decreases strictly by
strict concavity of the logarithm. The product $sk$ is continuous and
strictly decreasing, with limits $+\infty$ at zero and $0$ at one.
The uniqueness statement concerns $a$. It does not classify all maximizing
economies. [`existsUnique_root`](AssetPricing/FrontierRoot.lean)

**2. Control the log term.** For $p=(1-a)/(D-a)$ and $q=p(1/a-k)\ge0$,
the key inequality holds for every $0<x\le D$:

$$
q(x-D)(x-a)\le (x-1)\bigl(\log x-\log a-k(x-a)\bigr).
$$

Write $z(x)$ for the bracketed expression. Concavity gives
$(x-a)z(x)\ge0$ even for $x<a$, while the tangent at $a$ gives
$z(x)\le (1/a-k)(x-a)$. Use $x-1=(1-p)(x-a)+p(x-D)$ and $x-D\le0$ to
combine the two bounds. In particular $a$ is **not** an assumed lower
bound on $Z$. [`exists_log_minorant`](AssetPricing/LogSecant.lean)

**3. Take expectations.** Substitute $x=Z$ and write $v=\operatorname{Var}(Z)$.
Using $\log Z=\log(F\beta)-\gamma X$ and $E[Z]=1$ yields

$$
kv+q(v-s^2)\le -\gamma\operatorname{Cov}(Z,X)
\le \gamma\sqrt v\,\sigma(X)\le \sqrt v\,s k .
$$

If $\sqrt v>s$, the first term alone exceeds the right side. Thus
$\sigma(Z)\le s$. Hansen–Jagannathan bounds the absolute Sharpe ratio by
$\sigma(Z)$. [`covariance_certificate`, `kernel_vol_bound`](AssetPricing/KernelFrontier.lean)

**4. Attain the upper bound.** The following two states have mean kernel one.

| State | Probability | $Z$ | Log growth | Risky return |
|---|---:|---:|---:|---:|
| At the floor | $p$ | $D$ | $\ell$ | $0$ |
| Higher consumption | $1-p$ | $a$ | $\log(F\beta/a)/\gamma$ | $F/((1-p)a)$ |

The two prices are one. The signed ratio equals $s$ and
$\gamma\sigma(X)=sk$. This proves attainment for any set of allowed
volatilities with positive greatest element $\varepsilon$.
[`exists_witness`](AssetPricing/FrontierWitness.lean)

## Feasibility and checks

* $D<1$ contradicts $E[Z]=1$.
* $D=1$ forces $X=\ell$ almost surely. If zero volatility is excluded,
  the feasible set is empty. Otherwise the maximum equals zero.
* At zero volatility with $D\ge1$, a constant kernel prices a volatile
  nonnegative return with zero premium.

[Boundary theorems](AssetPricing/JointBound.lean) distinguish a zero optimum
from an empty feasible set. The [numerical proof](AssetPricing/FrontierExample.lean)
uses rational inequalities for $\log 2$ and the tangent bounds for $\log a$.
The [regression tests](scripts/check_joint.lean) exercise a non-unit rate and
the distinction between feasibility and attainment.
