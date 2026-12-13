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
