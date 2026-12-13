# Proof guide

Write $X=\log(C_1/C_0)$ for log consumption growth, $m=\beta\exp(-\gamma X)$ for the stochastic discount factor (SDF), and $\sigma$ for standard deviation. A risky gross return $R$ and a constant risk-free gross return $R_f$ satisfy

$$
E[mR]=1,\qquad E[m]R_f=1.
$$

The proofs take these equations as the pricing conditions. The two examples below verify them by integration. All numerical thresholds are inputs to the examples or theorems.

## 1. An arbitrary target

[**Thresholds.lean**](AssetPricing/Thresholds.lean) · `AssetPricing.RareDisaster.exists_rare_disaster`

Choose a discount parameter $\beta>0$, relative risk aversion $\gamma>0$, a cap $\varepsilon>0$ and a target $S>0$. The theorem supplies a scale $t>1$ with all of the following properties.

- Both the disaster probability and log consumption volatility lie strictly between zero and $\varepsilon$.
- The CRRA formula holds in both states. The risky payoff and a safe payoff of one each cost one.
- The return has positive volatility. Its **signed** Sharpe ratio exceeds $S$ and equals $\sigma(m)/E[m]$.
- The same economy satisfies $\gamma < \sqrt{\log(1+S^2)}/\sigma(X)$, reversing the Gaussian bound at the target $S$.

### How the scale works

Let $p=1/(1+t^4)$. The two states have identical prices, so their SDF values are $1/(2p)$ and $1/(2(1-p))$. The ratio of these values is $t^4$. Setting $X=-\log(m/\beta)/\gamma$ makes the difference between normal and disaster log growth exactly $4\log(t)/\gamma$.

For any two-state payoff $f$, its standard deviation is the absolute gap between its values multiplied by $\sqrt{p(1-p)}=t^2/(1+t^4)$. Substituting the values of $X$ and the gross return $R$ gives

$$
\sigma(X)=\frac{4t^2\log t}{\gamma(1+t^4)},\quad
E[R]=\frac{2t^4}{1+t^4},\quad
\sigma(R)=\frac{2t^2}{1+t^4}.
$$

The numerator of the signed Sharpe ratio approaches one while its denominator approaches zero. The proof uses finite inequalities throughout. Put

$$
\delta=\min\left\{\varepsilon,\frac{\sqrt{\log(1+S^2)}}{\gamma}\right\},
\qquad
t>\max\left\{2S+1,\frac1\varepsilon,\frac4{\gamma\delta}\right\}.
$$

The bound $\log t<t$ implies $\sigma(X)<4/(\gamma t)<\delta$. The other two restrictions give $p<\varepsilon$ and $(t^4-1)/(2t^2)>S$. This proves all the strict inequalities with a single choice of $t$.

## 2. The Gaussian benchmark

[**Lognormal.lean**](AssetPricing/Lognormal.lean) · `lognormal_sdf_vol_ratio`

[**EquityPremium.lean**](AssetPricing/EquityPremium.lean) · `gamma_lower_bound` and `equity_premium_puzzle`

Suppose $X$ has the Gaussian law $N(\mu,\sigma_c^2)$ with $\sigma_c>0$ and $\beta>0$. There is no distributional assumption on the return. Let $S>0$ be a lower bound on its absolute Sharpe ratio. The proof centers the SDF and the return in real $L^2$ and uses Cauchy–Schwarz to obtain

$$
S\le\frac{\lvert E[R]-R_f\rvert}{\sigma(R)}
\le\frac{\sigma(m)}{E[m]}
=\sqrt{\exp(\gamma^2\sigma_c^2)-1}.
$$

The last equality follows by evaluating [Mathlib's Gaussian moment-generating function](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Distributions/Gaussian/Real.html#ProbabilityTheory.mgf_gaussianReal) at $-\gamma$ and $-2\gamma$. Gaussianity suffices for this moment identity. For a fixed $\gamma$, any law matching the same second-moment ratio also gives the equality.

The theorem derives square integrability of $R$. The nonzero integral of $mR$ gives integrability of the product. Dividing by the positive measurable kernel gives almost-everywhere measurability of $R$. The positive lower bound rules out zero standard deviation, so Mathlib's real-valued variance gives a finite second moment.

Inverting the inequality yields $\lvert\gamma\rvert\ge\sqrt{\log(1+S^2)}/\sigma_c$. At $S=0.4$ and $\sigma_c=0.02$ the right side is approximately $19.26266$. Lean proves the strict bound $19<\lvert\gamma\rvert$ using the rational certificate

$$
(19\cdot0.02)^2 < 4(1-53/55) \le 4\log(55/53) \le \log(1.16).
$$

The proof uses $(55/53)^4<1.16$ and $\log x\ge 1-1/x$ for $x>0$.

## 3. A fixed numerical example

[**Disaster.lean**](AssetPricing/Disaster.lean) · `Disaster.disaster_counterexample` and `Disaster.not_gaussian`

This separate example fixes $\beta=1$ and $\gamma=5$. Consumption halves in the disaster state and stays constant otherwise.

| State | Probability | Gross consumption growth | SDF | Gross risky return |
|---|---:|---:|---:|---:|
| Normal | $2500/2501$ | 1 | 1 | $2501/2500$ |
| Disaster | $1/2501$ | $1/2$ | 32 | 0 |

Direct integration gives $E[mR]=1$, $R_f=2501/2532$, $E[R]=1$ and $\sigma(R)=1/50$. Lean proves the exact identities and the strict inequalities

$$
0<\sigma(X)=\frac{50\log 2}{2501}<0.02,\qquad
\frac{\lvert E[R]-R_f\rvert}{\sigma(R)}=\frac{1550}{2532}>0.4.
$$

If this $X$ had any Gaussian law, its variance would fix the variance parameter. The numerical benchmark would then imply $19<5$. This contradiction rules out every Gaussian law, including a degenerate one.

## Related formalizations

- [MathFin](https://formal-applied-math.github.io/formal-mathfin/m/MathFin.Choice.Portfolio.StochasticDiscountFactor.html) proves a general Hansen–Jagannathan bound. The Gaussian and [consumption-floor results](FLOOR.md) share a [centered inner product argument](AssetPricing/HansenJagannathan.lean). The two-state construction proves equality by explicit integration.
- [EconLean](https://github.com/geometrikz/econlib/blob/main/EconLean/Macro/Consumption/EquityPremiumPuzzle.lean) studies the equity premium and risk-free rate puzzles with log returns affine in a Gaussian shock.
- [LeanEconomics](https://github.com/LeanEconomics/DynamicProgramming/blob/main/LjungqvistSargent/AssetPricingEmpirics/LSAssetPricingEmpirics/EquityPremium.lean) formalizes joint lognormal calculations from the asset pricing chapter of Ljungqvist and Sargent.

The contribution here is the Lean development connecting a Gaussian Sharpe-ratio bound to a fixed numerical counterexample and a family that works for arbitrary positive thresholds. The examples describe one-period pricing equations. Empirical estimation, household optimization and market clearing are outside their scope.
