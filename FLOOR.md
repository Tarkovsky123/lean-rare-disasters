# How a floor on consumption limits the Sharpe ratio

Fix the discount parameter $\beta>0$, risk aversion $\gamma>0$ and gross
risk-free return $F>0$. In a one-period economy let $X=\log(c_1/c_0)$ be
measurable and bounded below by $\ell$ almost surely. Then

$$
0<m=\beta\exp(-\gamma X)\le B=\beta\exp(-\gamma\ell).
$$

The pricing equations are $E[m]F=1$ and $E[mR]=1$. Assume a square-integrable
risky return $R$ with positive standard deviation. Write $S=(E[R]-F)/\sigma(R)$
for its signed Sharpe ratio.

## The exact range at a fixed rate

A **positive** target $S$ is attainable if and only if

$$
1+S^2 < BF .
$$

[`sharpe_of_floor`, `attainable_iff`, `positive_range`, `sharp_bound`](AssetPricing/ConsumptionFloor.lean)

Necessity holds for arbitrary probability spaces, even allowing signed returns.
Sufficiency uses just two states and a nonnegative return. When $BF>1$ the
least upper bound is $\sqrt{BF-1}$ and no economy attains it. When $BF=1$
the kernel is constant and every priced return has zero premium. When $BF<1$
the bond equation is impossible.

### Why is the inequality strict?

The [Hansen–Jagannathan bound](AssetPricing/HansenJagannathan.lean) and
[Mathlib's Bhatia–Davis inequality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Moments/Variance.html#ProbabilityTheory.variance_le_sub_mul_sub)
give

$$
S^2 \le \frac{\operatorname{Var}(m)}{E[m]^2}
     \le \frac{B-E[m]}{E[m]}=BF-1.
$$

Equality would imply $E[m(B-m)]=0$. The integrand is nonnegative and $m$
is strictly positive. Hence $m=B$ almost surely and $S=0$.
[`sharpe_of_cap`](AssetPricing/CappedKernel.lean) checks this step.

### How to attain any interior value

For a positive target with $1+S^2<BF$, put $u=(BF-1)/S$. Then $u>S$.

| State | Probability | Pricing kernel | Risky return |
|---|---:|---:|---:|
| At the floor | $1/(1+u^2)$ | $(1+Su)/F=B$ | $0$ |
| Above the floor | $u^2/(1+u^2)$ | $(u-S)/(uF)$ | $F(1+u^2)/(u(u-S))$ |

Both prices equal one, $\sigma(R)=F/(u-S)$ and the signed Sharpe ratio
equals $S$. Recover consumption from $X=-\log(m/\beta)/\gamma$.
The bound on the kernel ensures $X\ge\ell$ in both states.

[`exists_capped_pair`](AssetPricing/SharpWitness.lean) ·
[`growth_of_kernel`](AssetPricing/ConsumptionFloor.lean)

## What if volatility is also constrained?

The exact range above leaves the mean and variance of log growth unrestricted.
If $X$ is square-integrable, the absolute slope of the kernel on $[\ell,\infty)$
is bounded by $\gamma B$. Comparing the squared deviations from the kernel
evaluated at mean growth gives

$$
\sigma(m)\le\gamma B\,\sigma(X),\qquad
\lvert S\rvert\le F\gamma B\,\sigma(X).
$$

For example, take $\ell=-\log 2$, $\beta=F=1$ and $\gamma=5$. Then $B=32$.
The floor alone gives the open interval $(0,\sqrt{31})$ for positive ratios.
Adding $\sigma(X)\le0.02$ gives $\lvert S\rvert\le3.2$. The [joint optimization theorem](JOINT.md)
sharpens this estimate to a maximum strictly between $0.8885$ and $0.8887$. The rate here differs from $2501/2532$ in the
[numerical disaster example](PROOFS.md).

[`kernel_vol_le`](AssetPricing/FloorVolatility.lean) ·
[`sharpe_le_growth_vol`, `half_consumption_iff`](AssetPricing/ConsumptionFloor.lean)

## What if the rate can vary across economies?

For every $\varepsilon,s>0$ there is a two-state economy with $X\ge\ell$,
$0<\sigma(X)<\varepsilon$ and $S>s$. Start with the
[rare-disaster construction](AssetPricing/Thresholds.lean) and add a constant
$c$ to both values of $X$ so the smaller one equals $\ell$. Multiply both
gross returns by $e^{\gamma c}$. The change in the kernel cancels the return
scaling in the two pricing equations. Both the Sharpe ratio and growth
volatility stay fixed, while mean growth and the risk-free rate can change.

[`exists_high_sharpe`](AssetPricing/FloatingRate.lean) ·
[Regression tests](scripts/check_floor.lean)

All results concern one-period prices. The floor constrains the ratio of
consumption at two dates. There is no restriction on an intra-period path,
and the constructions do not impose market clearing.
