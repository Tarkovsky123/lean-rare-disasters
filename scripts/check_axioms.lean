import AssetPricing
import Lean

open Lean Elab Command

/-- Check every transitive dependency against the project's axiom policy. -/
private def checkAxioms (name : Name) : CommandElabM Unit := do
  for ax in ← collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{name} depends on unexpected axiom {ax}"

/-- Audit by source module, including private declarations and names outside the project namespace. -/
elab "#audit_library" : command => do
  let env ← getEnv
  for path in ← System.FilePath.walkDir "AssetPricing" do
    if path.extension == some "lean" then
      let modName ← moduleNameOfFileName path none
      unless (env.getModuleIdx? modName).isSome do
        throwError "{path} is missing from the imports of AssetPricing.lean"
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`AssetPricing).isPrefixOf modName then
      modules := modules + 1
      for name in data.constNames do
        checkAxioms name
        declarations := declarations + 1
  logInfo m!"Audited {declarations} declarations across {modules} AssetPricing modules."

#audit_library

-- Keep explicit reports as a regression check for renamed or removed theorems.
/-- Print the transitive axioms and fail the check on any unexpected dependency. -/
elab "#check_axioms " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  elabCommand (← `(#print axioms $decl))
  withRef decl <| checkAxioms name

-- Gaussian benchmark and its numerical consequence.
#check_axioms AssetPricing.crraSDF_sq
#check_axioms AssetPricing.memLp_crraSDF
#check_axioms AssetPricing.integral_crraSDF
#check_axioms AssetPricing.integral_crraSDF_pos
#check_axioms AssetPricing.integral_sq_crraSDF
#check_axioms AssetPricing.lognormal_sdf_vol_ratio

#check_axioms AssetPricing.gamma_lower_bound_of_vol
#check_axioms AssetPricing.gamma_lower_bound
#check_axioms AssetPricing.nineteen_lt_gamma_bound
#check_axioms AssetPricing.equity_premium_puzzle

-- A calibrated two-state example.
#check_axioms AssetPricing.Disaster.memLp_two
#check_axioms AssetPricing.Disaster.integral_P
#check_axioms AssetPricing.Disaster.volatility
#check_axioms AssetPricing.Disaster.m_true
#check_axioms AssetPricing.Disaster.m_false
#check_axioms AssetPricing.Disaster.priced_return
#check_axioms AssetPricing.Disaster.priced_risk_free
#check_axioms AssetPricing.Disaster.consumption_vol
#check_axioms AssetPricing.Disaster.consumption_vol_pos
#check_axioms AssetPricing.Disaster.consumption_vol_lt
#check_axioms AssetPricing.Disaster.consumption_vol_le
#check_axioms AssetPricing.Disaster.mean_return
#check_axioms AssetPricing.Disaster.return_vol
#check_axioms AssetPricing.Disaster.sharpe_eq
#check_axioms AssetPricing.Disaster.sharpe_gt
#check_axioms AssetPricing.Disaster.sharpe_ge
#check_axioms AssetPricing.Disaster.sharpe_eq_sdf_vol
#check_axioms AssetPricing.Disaster.not_gaussian
#check_axioms AssetPricing.Disaster.disaster_counterexample

-- Rare disasters with variable consumption volatility and Sharpe thresholds.
#check_axioms AssetPricing.RareDisaster.mean
#check_axioms AssetPricing.RareDisaster.volatility
#check_axioms AssetPricing.RareDisaster.kernel_pos
#check_axioms AssetPricing.RareDisaster.crra_eq
#check_axioms AssetPricing.RareDisaster.priced_bond
#check_axioms AssetPricing.RareDisaster.priced_payoff
#check_axioms AssetPricing.RareDisaster.growth_gap
#check_axioms AssetPricing.RareDisaster.growth_vol
#check_axioms AssetPricing.RareDisaster.payoff_vol_pos
#check_axioms AssetPricing.RareDisaster.sharpe_eq
#check_axioms AssetPricing.RareDisaster.sharpe_eq_kernel_vol
#check_axioms AssetPricing.RareDisaster.disaster_probability
#check_axioms AssetPricing.RareDisaster.growth_vol_lt
#check_axioms AssetPricing.RareDisaster.sharpe_gt
#check_axioms AssetPricing.RareDisaster.exists_rare_disaster

-- Finite-state support for the two premium bounds.
#check_axioms AssetPricing.FiniteEconomy.E_const
#check_axioms AssetPricing.FiniteEconomy.E_add
#check_axioms AssetPricing.FiniteEconomy.E_sub
#check_axioms AssetPricing.FiniteEconomy.E_const_mul
#check_axioms AssetPricing.FiniteEconomy.E_mul_const
#check_axioms AssetPricing.FiniteEconomy.E_nonneg
#check_axioms AssetPricing.FiniteEconomy.cov_comm
#check_axioms AssetPricing.FiniteEconomy.cov_eq_centered
#check_axioms AssetPricing.FiniteEconomy.variance_eq_centered_sq
#check_axioms AssetPricing.FiniteEconomy.variance_nonneg
#check_axioms AssetPricing.FiniteEconomy.stdDev_nonneg
#check_axioms AssetPricing.FiniteEconomy.stdDev_sq
#check_axioms AssetPricing.FiniteEconomy.risk_premium
#check_axioms AssetPricing.FiniteEconomy.abs_cov_le
#check_axioms AssetPricing.FiniteEconomy.hj_bound

-- Option replication, the Martin bound, its sign condition and a counterexample.
#check_axioms AssetPricing.FiniteEconomy.cov_nonpos_of_antivary
#check_axioms AssetPricing.FiniteEconomy.cov_mul_return_nonpos_of_power
#check_axioms AssetPricing.FiniteEconomy.cov_mul_return_eq_zero_of_log
#check_axioms AssetPricing.FiniteEconomy.rnWeight_nonneg
#check_axioms AssetPricing.FiniteEconomy.sum_rnWeight
#check_axioms AssetPricing.FiniteEconomy.sum_rnWeight_mul
#check_axioms AssetPricing.FiniteEconomy.rnWeight_return
#check_axioms AssetPricing.FiniteEconomy.rnVariance_nonneg
#check_axioms AssetPricing.FiniteEconomy.rnVariance_div
#check_axioms AssetPricing.FiniteEconomy.martin_identity
#check_axioms AssetPricing.FiniteEconomy.martin_lower_bound
#check_axioms AssetPricing.FiniteEconomy.martin_hj_bounds
#check_axioms AssetPricing.FiniteEconomy.martin_bound_of_power
#check_axioms AssetPricing.FiniteEconomy.martin_eq_of_log
#check_axioms AssetPricing.OptionStrip.put_integrable
#check_axioms AssetPricing.OptionStrip.call_integrable
#check_axioms AssetPricing.OptionStrip.replicate
#check_axioms AssetPricing.Martin.discounted_square
#check_axioms AssetPricing.Martin.covariance_discounted
#check_axioms AssetPricing.Martin.premium_decomposition
#check_axioms AssetPricing.Martin.strip_replication
#check_axioms AssetPricing.Martin.svix_replication
#check_axioms AssetPricing.Martin.svix_premium_identity
#check_axioms AssetPricing.Martin.svix_lower_bound_iff
#check_axioms AssetPricing.Martin.svix_lower_bound
#check_axioms AssetPricing.Disaster.priced_market
#check_axioms AssetPricing.Disaster.discounted_covariance
#check_axioms AssetPricing.Disaster.svix_overstates_premium

-- General covariance and pricing bounds shared by the Gaussian and floor results.
#check_axioms AssetPricing.abs_cov_le
#check_axioms AssetPricing.sharpe_le_sdf_vol

-- Finite-strike replication, mesh error and tail prices.
#check_axioms AssetPricing.StrikeGrid.lowerSum_nonneg
#check_axioms AssetPricing.StrikeGrid.hinge_error
#check_axioms AssetPricing.Martin.tail_integrable
#check_axioms AssetPricing.Martin.tail_le
#check_axioms AssetPricing.Martin.tail_eq_zero
#check_axioms AssetPricing.Martin.grid_replication
#check_axioms AssetPricing.Martin.grid_payoff_error
#check_axioms AssetPricing.Martin.grid_error
#check_axioms AssetPricing.Martin.grid_lower_bound

-- Fixed-rate sharpness, volatility bounds and the free-rate counterexample.
#check_axioms AssetPricing.ConsumptionFloor.memLp_of_cap
#check_axioms AssetPricing.ConsumptionFloor.sharpe_of_cap
#check_axioms AssetPricing.ConsumptionFloor.exists_capped_pair
#check_axioms AssetPricing.ConsumptionFloor.cap_bounds
#check_axioms AssetPricing.ConsumptionFloor.kernel_lipschitz
#check_axioms AssetPricing.ConsumptionFloor.kernel_vol_le
#check_axioms AssetPricing.ConsumptionFloor.exists_high_sharpe
#check_axioms AssetPricing.ConsumptionFloor.sharpe_of_floor
#check_axioms AssetPricing.ConsumptionFloor.sharpe_le_growth_vol
#check_axioms AssetPricing.ConsumptionFloor.growth_of_kernel
#check_axioms AssetPricing.ConsumptionFloor.attainable_iff
#check_axioms AssetPricing.ConsumptionFloor.positive_range
#check_axioms AssetPricing.ConsumptionFloor.sharp_bound
#check_axioms AssetPricing.ConsumptionFloor.half_consumption_iff

-- The exact joint bound with a consumption floor and a volatility budget.
#check_axioms AssetPricing.JointBound.exists_log_minorant
#check_axioms AssetPricing.JointBound.covariance_certificate
#check_axioms AssetPricing.JointBound.kernel_vol_bound
#check_axioms AssetPricing.JointBound.sharpe_le_of_minorant
#check_axioms AssetPricing.JointBound.logSlope_pos
#check_axioms AssetPricing.JointBound.frontier_pos
#check_axioms AssetPricing.JointBound.frontier_strictAnti
#check_axioms AssetPricing.JointBound.existsUnique_root
#check_axioms AssetPricing.JointBound.exists_witness
#check_axioms AssetPricing.JointBound.joint_upper
#check_axioms AssetPricing.JointBound.one_le_normalized_cap
#check_axioms AssetPricing.JointBound.unit_cap_forces_floor
#check_axioms AssetPricing.JointBound.boundary_premium
#check_axioms AssetPricing.JointBound.no_ratios_of_unit_cap
#check_axioms AssetPricing.JointBound.zero_mem_ratios
#check_axioms AssetPricing.JointBound.boundary_maximum
#check_axioms AssetPricing.JointBound.frontier_isGreatest
#check_axioms AssetPricing.JointBound.sharp_joint_bound
#check_axioms AssetPricing.JointBound.numerical_frontier
#check_axioms AssetPricing.JointBound.half_consumption_maximum
