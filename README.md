# Rare disasters and the equity premium

[![Lean CI](https://github.com/Tarkovsky123/lean-rare-disasters/actions/workflows/lean.yml/badge.svg)](https://github.com/Tarkovsky123/lean-rare-disasters/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.37.0--rc2-36566D)](lean-toolchain)
[![License](https://img.shields.io/badge/license-Apache--2.0-476958)](LICENSE)

**How large can the Sharpe ratio be when consumption growth is almost constant?**
This Lean 4 project compares three settings under the same CRRA pricing rule
$m = \beta \exp(-\gamma X)$, where $X$ is log consumption growth.

* **Gaussian growth.** An absolute Sharpe ratio of at least 0.4 and log growth
  volatility of at most 2% imply $\lvert\gamma\rvert > 19$ for positive volatility.
* **Two states.** Fix any $\beta,\gamma>0$. A single risky payoff taking the values
  0 and 2 can have an arbitrarily large **positive** Sharpe ratio while both the
  disaster probability and the standard deviation of $X$ become arbitrarily small.
  The risk-free gross return stays at one.
* **A floor on consumption.** Keep the gross risk-free return $F$ fixed and
  require $X\ge\ell$. A positive Sharpe ratio $S$ is attainable exactly when
  $1+S^2 < F\beta\exp(-\gamma\ell)$, with no separate volatility constraint.
  [See the sharp bound and what happens when the rate can vary](FLOOR.md).

The [main theorem](AssetPricing/Thresholds.lean) constructs the second economy
for every pair of positive thresholds. The [proof guide](PROOFS.md) gives
the construction, its assumptions and the link to the Gaussian benchmark.

## The construction

Choose $t>1$. Both states cost one half per unit of state-contingent payoff.
The disaster becomes less likely as $t$ rises, so the pricing kernel in that
state must rise to keep its price fixed.

| State | Probability | Gross risky return | Pricing kernel |
|---|---:|---:|---:|
| Normal | $t^4/(1+t^4)$ | 2 | $(1+t^4)/(2t^4)$ |
| Disaster | $1/(1+t^4)$ | 0 | $(1+t^4)/2$ |

Set $X=-\log(m/\beta)/\gamma$. The proof verifies $E[m]=E[mR]=1$ and derives

$$
\sigma(X)=\frac{4t^2\log t}{\gamma(1+t^4)},\qquad
\frac{E[R]-1}{\sigma(R)}=\frac{t^4-1}{2t^2}=\frac{\sigma(m)}{E[m]}.
$$

The payoff attains the Hansen–Jagannathan bound. The construction allows the
severity of the disaster to grow. It places no fixed lower bound on consumption
growth and makes no claim about the existence of a market-clearing equilibrium.

## How much does a consumption floor change?

Suppose consumption can fall by at most half. At $\beta=F=1$ and $\gamma=5$,
the positive attainable Sharpe ratios form the open interval $(0,\sqrt{31})$.
Every interior value can be attained by a nonnegative return in two states.
No distribution attains the upper endpoint. Further limiting log growth
volatility to 2% makes the maximum attainable. Its value is **strictly
between 0.8885 and 0.8887**. The same two-state economy maximizes the ratio
whether log growth volatility is capped at 2% or fixed at exactly 2%.

More generally, fix positive preferences and a gross risk-free rate $F$.
Set $D=F\beta\exp(-\gamma\ell)>1$ for log growth floor $\ell$.
For a positive volatility budget $\varepsilon$, solve for $0<a<1$:

$$
\sqrt{(D-1)(1-a)}\,\frac{\log D-\log a}{D-a}=\gamma\varepsilon .
$$

The maximum is $\sqrt{(D-1)(1-a)}$. Mean log growth is free in this result.
[Read the proof, boundary cases and numerical certificate](JOINT.md).

## When does the option bound hold?

[Martin's SVIX bound](https://academic.oup.com/qje/article/132/1/367/2724543)
uses put and call prices to bound the annualized expected excess return.
We integrate over all nonnegative strikes and prove

$$
R_f\,\mathrm{SVIX}^2\le\frac{E[R]-R_f}{\tau}
\quad\Longleftrightarrow\quad
\operatorname{Cov}(mR,R)\le0.
$$

In the fixed disaster example the equity premium is positive, yet the one-year
option forecast exceeds it by **exactly four basis points**. The asset pays
zero in the disaster and the discount factor is one in normal times, so
$mR=R$. The covariance on the right is therefore strictly positive.

For finitely many strikes, price each interval at the endpoint farther
from the forward. Twice the width-weighted sum is a lower bound for the
one-period option term. After removing both tails, the remaining error
is at most twice the largest strike spacing.

[Read the replication proof, finite-strike estimates and sign tests](SVIX.md).

## What Lean checks

| Result | Entry point |
|---|---|
| Joint optimum for a consumption floor and a volatility budget | [`JointBound.sharp_joint_bound`](AssetPricing/JointBound.lean) |
| Two-state economy with nonnegative payoffs at the maximum | [`JointBound.exists_witness`](AssetPricing/FrontierWitness.lean) |
| Certified interval for the 50% floor and 2% volatility example | [`JointBound.half_consumption_maximum`](AssetPricing/FrontierExample.lean) |
| Sharp bound at fixed preferences, consumption floor and rate | [`ConsumptionFloor.attainable_iff`, `sharp_bound`](AssetPricing/ConsumptionFloor.lean) |
| A volatility bound using the maximum slope of the pricing kernel | [`ConsumptionFloor.kernel_vol_le`](AssetPricing/FloorVolatility.lean) |
| Unbounded ratios with a floor and arbitrarily small growth volatility when the rate can vary | [`ConsumptionFloor.exists_high_sharpe`](AssetPricing/FloatingRate.lean) |
| Discretization error, tail price and a finite-quote lower bound | [`Martin.grid_error`, `grid_lower_bound`](AssetPricing/SVIXGrid.lean) |
| Option replication, annualization and the necessary and sufficient sign condition | [`Martin.svix_lower_bound_iff`](AssetPricing/SVIX.lean) |
| The four-basis-point gap | [`Disaster.svix_overstates_premium`](AssetPricing/SVIXExample.lean) |
| Finite-state risk-neutral weights and the two bounds on the premium | [`FiniteEconomy.martin_hj_bounds`](AssetPricing/Martin.lean) |
| Arbitrary thresholds, both prices, strict violation of the Gaussian bound and equality in the SDF bound | [`RareDisaster.exists_rare_disaster`](AssetPricing/Thresholds.lean) |
| A separate example with risk aversion 5, disaster probability $1/2501$ and absolute Sharpe ratio $1550/2532$ | [`Disaster.disaster_counterexample`, `Disaster.sharpe_eq`, `Disaster.not_gaussian`](AssetPricing/Disaster.lean) |
| The Gaussian lower bound and the strict numerical certificate $\lvert\gamma\rvert>19$ | [`gamma_lower_bound`, `equity_premium_puzzle`](AssetPricing/EquityPremium.lean) |
| CRRA discount-factor moments from Mathlib's Gaussian moment-generating function | [`lognormal_sdf_vol_ratio`](AssetPricing/Lognormal.lean) |

All names are relative to `AssetPricing`. The [two-state family](AssetPricing/Thresholds.lean)
imports only Mathlib and can be read independently.

## Reproduce the checks

With [elan](https://github.com/leanprover/elan) and Git installed, run these
commands from the repository root in Bash. The first command downloads the
cache for the [pinned dependencies](lake-manifest.json).

```bash
lake exe cache get
lake build
bash scripts/check_sources.sh
lake env lean scripts/check_axioms.lean
lake env lean scripts/check_svix.lean
lake env lean scripts/check_grid.lean
lake env lean scripts/check_floor.lean
lake env lean scripts/check_joint.lean
```

The [source check](scripts/check_sources.sh) scans the root and all submodules.
The [axiom audit](scripts/check_axioms.lean) checks that every source module
is imported, inspects the transitive dependencies of all project declarations
and prints the axioms of the named results. It allows only `propext`,
`Classical.choice` and `Quot.sound`.

## Context

This repository formalizes a comparison between a Gaussian benchmark and
explicit two-state economies. The economic ideas have a long history, including
[Mehra and Prescott on the equity premium](https://doi.org/10.1016/0304-3932%2885%2990061-3),
[Hansen and Jagannathan on pricing kernels](https://doi.org/10.1086/261749)
and [Barro on rare events](https://www.nber.org/papers/w11310).
See [related Lean work](PROOFS.md#related-formalizations) for other treatments.

[Apache License 2.0](LICENSE)
