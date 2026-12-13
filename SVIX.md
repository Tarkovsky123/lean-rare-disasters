# Option prices and the equity premium

This is a one-period formalization of [Ian Martin (2017), *What Is the Expected Return on the Market?*](https://academic.oup.com/qje/article/132/1/367/2724543), equations (4), (5) and (11)–(15). The probability law is fixed at the pricing date. The proof does not require a parametric distribution for returns.

## Units and assumptions

The underlying costs one and delivers gross return $R$. A nonnegative pricing kernel $m$ satisfies $E[mR]=1$ and $E[m]R_f=1$, where $R_f>0$ is the gross risk-free return. The zero-price forward has delivery price $E[mR]/E[m]=R_f$.

The [market assumptions](AssetPricing/SVIX.lean) require measurable $m,R$, both nonnegative almost surely, and integrable $R$ and $mR^2$. The return itself need not have a finite second moment under the physical law. Time to maturity $\tau$ is positive and measured in years.

Strikes refer to total payoffs per unit invested. With deterministic dividends worth $D$ at maturity, an ex-dividend index strike $K$ corresponds to $k=(K+D)/S_t$. Random dividends generally require a separate treatment.

## From option payoffs to a bound

1. [Statewise replication](AssetPricing/OptionStrip.lean). For realized return $r\ge0$, only the interval between $r$ and the forward contributes to the two integrals. The resulting triangle has area $(r-R_f)^2/2$.
2. [Pricing the strip](AssetPricing/SVIX.lean). Define $P(k)=E[m(k-R)^+]$ and $C(k)=E[m(R-k)^+]$. Integrability of the discounted squared deviation lets us apply Fubini's theorem, including on the unbounded call interval. Lean proves

$$
\tau R_f\,\mathrm{SVIX}^2
=2\left(\int_0^{R_f}P(k)\,dk+\int_{R_f}^{\infty} C(k)\,dk\right)
=E[m(R-R_f)^2].
$$

3. [Premium decomposition](AssetPricing/PremiumDecomposition.lean). Expand the square and use both pricing equations. Subtracting the covariance gives the exact premium.

$$
\frac{E[R]-R_f}{\tau}=R_f\,\mathrm{SVIX}^2-\frac{\operatorname{Cov}(mR,R)}{\tau}.
$$

The final term determines whether the option forecast is a lower bound. A positive premium only gives a sign for $\operatorname{Cov}(m,R)$. The extra factor $R$ matters.

## Finite-state interpretation

The general replication proof works with the density $R_fm$ substituted into the variance formula. The [finite-state proof](AssetPricing/Martin.lean) constructs the risk-neutral probabilities $q_i=p_im_iR_f$ explicitly and verifies their sum and mean return. With nonnegative state prices and $\operatorname{Cov}(mR,R)\le0$,

$$
\frac{\operatorname{Var}_Q(R)}{R_f}\le E[R]-R_f\le R_f\,\sigma(m)\sigma(R).
$$

The algebraic comparison also holds for signed returns. Identification of its left side with the strip of nonnegative strikes uses $R\ge0$. A [power kernel](AssetPricing/PowerKernel.lean) $m=aR^{-\gamma}$ with $R>0$, $a>0$ and $\gamma\ge1$ suffices for the sign condition. At $\gamma=1$ the lower bound is exact. Applying this sufficient condition to consumption utility requires a link between consumption and the market return.

## Checks on the sign

In the [fixed disaster economy](AssetPricing/SVIXExample.lean), $mR=R$ and the covariance is $1/2500$. With $\tau=1$ we get

$$
E[R]-R_f=\frac{31}{2532},\qquad R_f\,\mathrm{SVIX}^2-(E[R]-R_f)=\frac1{2500}.
$$

The [regression tests](scripts/check_svix.lean) also vary state prices while holding the two probabilities and payoffs fixed. They check both signs and equality over three different horizons, and verify replication at a zero payoff.

## Finite strikes

[Definition and bounds](AssetPricing/SVIXGrid.lean) · `gridPrice`, `grid_error`, `grid_lower_bound`

Write $F=R_f$. Start at the forward and move outward on each side, using
puts below $F$ and calls above it. Let the successive widths be $w_i$ and
$v_j$, with partial sums $a_i$ and $b_j$. The lowest and highest strikes
are $L=F-\sum_i w_i\ge0$ and $U=F+\sum_j v_j$. Price the portfolio at the
farther endpoint of each interval:

$$
G=2\left(\sum_i w_i P(F-a_i)+\sum_j v_j C(F+b_j)\right).
$$

Suppose each width lies in $[0,h]$. The two grids may be irregular or
empty. With the same pricing kernel for all quotes, define the tail price

$$
T=E[m((L-R)_+^2+(R-U)_+^2)].
$$

Lean verifies the following two statements. Only the final comparison to the
expected excess return requires the negative correlation condition.

$$
0\le \tau F\,\mathrm{SVIX}^2-G-T\le 2h,
\qquad
0\le G/\tau\le F\,\mathrm{SVIX}^2\le (E[R]-F)/\tau .
$$

For one option and one interval, the error in twice the area is the
**squared fall in payoff** between the two endpoints. This is at most
$h$ times that fall. [Summing the drops](AssetPricing/StrikeGrid.lean)
gives a statewise bound of $h(R+F)$, which costs exactly $2h$ by the two
pricing equations. The annualized mesh bound is therefore $2h/\tau$.

The [tail price](AssetPricing/OptionTail.lean) vanishes when the return
lies in $[L,U]$ almost surely. A finite discounted third moment gives the
separate estimate $T\le L^2/F+E[mR^3]/U$. No such moment is needed for the
mesh bound. A finer grid over the same range need not reduce the tail price.

This is a conservative portfolio of model-consistent quotes. The rule
differs from the centered weights in [Martin's Appendix B](https://academic.oup.com/qje/article/132/1/367/2724543).
It does not optimize over portfolios or model bid–ask spreads.
[Finite-grid tests](scripts/check_grid.lean) check the pricing conventions.
