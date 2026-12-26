module
import Smoke.Solution
import FourCycles.ChordRotation
import FourCycles.AnalyticRay
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Check actual names, hypotheses and proof dependencies in the common environment. -/
#print axioms DH5Smoke.interfaces
#check I41.exists_parametric_firstReturnMap
#print axioms I41.exists_parametric_firstReturnMap
#print axioms I41.exists_isFirstReturnMap_of_periodicOrbit
#print axioms I41.isFirstReturnMap_returnMultiplicity_eq
#print axioms I41.limitCycleMultiplicity_eq_returnMultiplicity
#print axioms I41.floquetMultiplier_eq_deriv
#print axioms I41.floquetMultiplier_eq_exp_integral_div
#print axioms I41.isLimitCycle_iff_returnMap_isolated
#print axioms I41.QuadField.limitCycleMultiplicity_pushforward
#print axioms I41.isPeriodicOrbit_of_closed_integral_curve
#print axioms I41.scalar_ode_barrier_lt
#check DRR.FirstHit.unique
#print axioms DRR.FirstHit.unique
#print axioms DRR.FirstHit.det
#print axioms DRR.Scalar.RegularSol.unique
#print axioms DRR.clock_exists
#check FourCycles.periodic_orbit_mark
#print axioms FourCycles.periodic_orbit_mark
#check FourCycles.Frame.chords_angular
#print axioms FourCycles.Frame.chords_angular
#check FourCycles.Flow.analytic_along
#print axioms FourCycles.Flow.analytic_along
#check FourCycles.Rotation.ray_section_flow
#print axioms FourCycles.Rotation.ray_section_flow
#check AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff
#print axioms AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff
#check integral_inv_sq_add_sq
#print axioms integral_inv_sq_add_sq
#check integral_univ_inv_one_add_sq
#print axioms integral_univ_inv_one_add_sq
#check Metric.exists_dist_lt_of_hausdorffDist_lt
#check Metric.exists_dist_lt_of_hausdorffDist_lt'
