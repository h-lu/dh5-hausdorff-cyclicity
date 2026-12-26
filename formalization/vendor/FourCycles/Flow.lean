module

public import FourCycles.Field
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-!
# Local analytic flow of a planar quadratic field

Solve the integral equation in the Banach space of continuous arcs on
`[-1,1]`, with elapsed time as a parameter. Its linearization in the arc
variable at zero elapsed time is the identity.
-/

open Filter Set
open scoped Topology ContDiff

namespace FourCycles.Flow

noncomputable section

abbrev J := Icc (-1 : ℝ) 1
abbrev Curve := C(J, Plane)

private def clip : ℝ → J := projIcc (-1 : ℝ) 1 (by norm_num)
private theorem clip_eq {t : ℝ} (ht : t ∈ J) : clip t = ⟨t, ht⟩ :=
  projIcc_of_mem _ ht

private def run (u : Curve) (s : ℝ) : Plane := u (clip s)

private theorem continuous_run (u : Curve) : Continuous (run u) :=
  u.continuous.comp continuous_projIcc

private def primitiveL : Curve →ₗ[ℝ] Curve where
  toFun u := ⟨fun s => ∫ t in 0..(s : ℝ), run u t,
    (intervalIntegral.continuous_primitive (continuous_run u).intervalIntegrable 0).comp
      continuous_subtype_val⟩
  map_add' u v := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_add ((continuous_run u).intervalIntegrable _ _)
      ((continuous_run v).intervalIntegrable _ _)
  map_smul' a u := by
    apply ContinuousMap.ext
    intro s
    exact intervalIntegral.integral_smul a (run u)

private def primitive : Curve →L[ℝ] Curve := primitiveL.mkContinuous 1 (by
  intro u
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro s
  calc
    ‖primitiveL u s‖ ≤ ‖u‖ * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => u.norm_coe_le_norm (clip t))
    _ ≤ ‖u‖ := by
      rw [sub_zero]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr s.property))

/-- Coefficient pairs in monomial order `x², xy, y², x, y, 1`. -/
abbrev Coeff := Fin 6 → Plane

def coefficients (F : Field) : Coeff :=
  ![(F.X.xx, F.Y.xx), (F.X.xy, F.Y.xy), (F.X.yy, F.Y.yy),
    (F.X.x, F.Y.x), (F.X.y, F.Y.y), (F.X.c, F.Y.c)]

def field (c : Coeff) : Field :=
  ⟨⟨(c 0).1, (c 1).1, (c 2).1, (c 3).1, (c 4).1, (c 5).1⟩,
   ⟨(c 0).2, (c 1).2, (c 2).2, (c 3).2, (c 4).2, (c 5).2⟩⟩

@[simp] theorem field_coefficients (F : Field) : field (coefficients F) = F := rfl

private def constant : Plane →L[ℝ] Curve := ContinuousLinearMap.const ℝ J

private def first : Curve →L[ℝ] Curve :=
  ContinuousLinearMap.compLeftContinuous ℝ J
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

private def second : Curve →L[ℝ] Curve :=
  ContinuousLinearMap.compLeftContinuous ℝ J
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

private def liftField (c : Coeff) (u : Curve) : Curve :=
  constant (c 0) * first u ^ 2 + constant (c 1) * first u * second u +
    constant (c 2) * second u ^ 2 + constant (c 3) * first u +
    constant (c 4) * second u + constant (c 5)

private theorem liftField_apply (c : Coeff) (u : Curve) (t : J) :
    liftField c u t = (field c).eval (u t) := by
  unfold liftField
  simp only [pow_two]
  unfold field Field.eval Poly.eval
  simp only [pow_two]
  rfl

/-- The field coefficients and initial position of a trajectory. -/
abbrev Data := Coeff × Plane

private def eqn (p : (Data × ℝ) × Curve) : Curve :=
  p.2 - (constant p.1.1.2 + p.1.2 • primitive (liftField p.1.1.1 p.2))

set_option maxHeartbeats 800000 in
private theorem eqn_smooth : ContDiff ℝ ω eqn := by
  unfold eqn liftField
  fun_prop

private theorem eqn_right (d : Data) (u : Curve) :
    (fderiv ℝ eqn ((d, 0), u) ∘L .inr ℝ (Data × ℝ) Curve).IsInvertible := by
  have hf := (eqn_smooth.differentiable (by simp) ((d, 0), u)).hasFDerivAt
  have hi : HasFDerivAt (fun v : Curve => ((d, (0 : ℝ)), v))
      (.inr ℝ (Data × ℝ) Curve) u :=
    (hasFDerivAt_const (d, (0 : ℝ)) u).prodMk (hasFDerivAt_id u)
  have hc := hf.comp u hi
  have hh : eqn ∘ (fun v : Curve => ((d, (0 : ℝ)), v)) = fun v => v - constant d.2 := by
    funext v
    simp [eqn]
  rw [hh] at hc
  exact ⟨ContinuousLinearEquiv.refl ℝ Curve,
    ((hasFDerivAt_id u).sub_const (constant d.2)).unique hc⟩

private theorem analytic_arcs (d : Data) :
    ∃ ψ : Data × ℝ → Curve, ψ (d, 0) = constant d.2 ∧ AnalyticAt ℝ ψ (d, 0) ∧
      (∀ᶠ a in 𝓝 (d, 0), eqn (a, ψ a) = 0) ∧
      (∀ᶠ p in 𝓝 ((d, 0), constant d.2), eqn p = 0 → ψ p.1 = p.2) := by
  have hc : ContDiffAt ℝ ω eqn ((d, 0), constant d.2) := eqn_smooth.contDiffAt
  have h₀ : eqn ((d, 0), constant d.2) = 0 := by simp [eqn]
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hi := eqn_right d (constant d.2)
  refine ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, ?_, ?_⟩
  · simpa only [h₀] using hc.eventually_apply_implicitFunction hn hi
  · filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hi] with p hp h
    exact hp.mp (h.trans h₀.symm)

private theorem eqn_apply {d : Data} {h : ℝ} {u : Curve} (hu : eqn ((d, h), u) = 0)
    (t : J) : u t = d.2 + h • ∫ s in 0..(t : ℝ), (field d.1).eval (run u s) := by
  have hh := congrArg (fun v : Curve => v t) (sub_eq_zero.mp hu)
  change u t = d.2 + h • ∫ s in 0..(t : ℝ), liftField d.1 u (clip s) at hh
  simpa only [liftField_apply, run] using hh

private def scale (u : Curve) (a : ℝ) : Curve :=
  ⟨fun s => run u (a * s), (continuous_run u).comp (continuous_const.mul continuous_subtype_val)⟩

private theorem dist_scale (u : Curve) (a : ℝ) (y : Plane) :
    dist (scale u a) (constant y) ≤ dist u (constant y) := by
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro t
  exact (ContinuousMap.dist_le (f := u) (g := constant y) dist_nonneg).mp le_rfl (clip (a * t))

private theorem scale_solve {d : Data} {h : ℝ} {u : Curve} (hu : eqn ((d, h), u) = 0)
    {a : ℝ} (ha : a ∈ J) : eqn ((d, h * a), scale u a) = 0 := by
  apply sub_eq_zero.mpr
  apply ContinuousMap.ext
  intro t
  have ht : a * (t : ℝ) ∈ J :=
    abs_le.mp (by rw [abs_mul]; exact mul_le_one₀ (abs_le.mpr ha) (abs_nonneg _) (abs_le.mpr t.property))
  have hsub := ordConnected_Icc.uIcc_subset (show (0 : ℝ) ∈ J by norm_num [J]) t.property
  have heq : (∫ s in 0..(t : ℝ), liftField d.1 (scale u a) (clip s)) =
      ∫ s in 0..(t : ℝ), (field d.1).eval (run u (a * s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [liftField_apply, clip_eq (hsub hs)]
    rfl
  change run u (a * t) = d.2 + (h * a) • ∫ s in 0..(t : ℝ), liftField d.1 (scale u a) (clip s)
  rw [heq, mul_smul, intervalIntegral.smul_integral_comp_mul_left
    (fun s => (field d.1).eval (run u s)), mul_zero]
  rw [run, clip_eq ht]
  exact eqn_apply hu _

private theorem eqn_deriv {d : Data} {h : ℝ} {u : Curve} (hu : eqn ((d, h), u) = 0)
    {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    HasDerivAt (run u) (h • (field d.1).eval (run u t)) t := by
  have hc : Continuous (fun s => (field d.1).eval (run u s)) := by
    have hcont : Continuous (field d.1).eval := by
      unfold Field.eval Poly.eval
      fun_prop
    exact hcont.comp (continuous_run u)
  apply (((hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul h).const_add d.2).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [run, clip_eq (Ioo_subset_Icc_self hs)]
  exact eqn_apply hu _

/-- Analytic local flow in the coefficients, initial condition and time,
with a single interval of existence for all sufficiently nearby data. -/
theorem analytic_local (d : Data) :
    ∃ f : Data × ℝ → Plane, ∃ U ∈ 𝓝 d, ∃ δ > (0 : ℝ), ∀ p ∈ U, f (p, 0) = p.2 ∧
      ∀ t ∈ Ioo (-δ) δ, AnalyticAt ℝ f (p, t) ∧
        HasDerivAt (fun s => f (p, s)) ((field p.1).eval (f (p, t))) t := by
  obtain ⟨ψ, h₀, han, he, hu⟩ := analytic_arcs d
  let f : Data × ℝ → Plane := fun p => run (ψ p) 1
  have hf : AnalyticAt ℝ f (d, 0) :=
    ((ContinuousMap.evalCLM ℝ (M := Plane) (clip 1)).analyticAt (ψ (d, 0))).comp han
  obtain ⟨ε, hε, hu'⟩ := Metric.eventually_nhds_iff.mp hu
  have hb : ∀ᶠ p in 𝓝 (d, 0), dist (ψ p) (constant d.2) < ε := by
    rw [← h₀]
    exact han.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and (he.and hb))
  obtain ⟨δ, hd, hd'⟩ := exists_between (lt_min hε hη)
  refine ⟨f, Metric.ball d δ, Metric.ball_mem_nhds _ hd, δ, hd, ?_⟩
  intro p hp
  have hdist (t : ℝ) (ht : |t| ≤ δ) : dist (p, t) (d, 0) < min ε η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨lt_trans hp hd', ht.trans_lt hd'⟩
  let u := ψ (p, δ)
  obtain ⟨_, heδ, hsmall⟩ := hh (lt_of_lt_of_le (hdist δ (abs_of_pos hd).le) (min_le_right _ _))
  have hrep (t : ℝ) (ht : |t| ≤ δ) : f (p, t) = run u (t / δ) := by
    have hrat : t / δ ∈ J := by
      apply abs_le.mp
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      exact ht
    have hsol := scale_solve heδ hrat
    rw [mul_div_cancel₀ _ hd.ne'] at hsol
    have hclose : dist ((p, t), scale u (t / δ)) ((d, 0), constant d.2) < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (hdist t ht) (min_le_left _ _), (dist_scale _ _ _).trans_lt hsmall⟩
    have hit := hu' hclose hsol
    change ψ (p, t) = scale u (t / δ) at hit
    unfold f
    rw [hit, run, clip_eq (show (1 : ℝ) ∈ J by norm_num [J])]
    change run u (t / δ * 1) = _
    rw [mul_one]
  constructor
  · rw [hrep 0 (by simpa using hd.le), zero_div, run, clip_eq (show (0 : ℝ) ∈ J by norm_num [J])]
    simpa using eqn_apply heδ ⟨0, by norm_num [J]⟩
  · intro t ht
    have ht' : |t| ≤ δ := (abs_lt.mpr ht).le
    refine ⟨(hh (lt_of_lt_of_le (hdist t ht') (min_le_right _ _))).1, ?_⟩
    have ht'' : t / δ ∈ Ioo (-1) 1 := by
      apply abs_lt.mp
      rw [abs_div, abs_of_pos hd, div_lt_one hd]
      exact abs_lt.mpr ht
    have heq : (fun s => f (p, s)) =ᶠ[𝓝 t] (run u ∘ fun s => s / δ) :=
      (isOpen_Ioo.eventually_mem ht).mono (fun s hs => hrep s (abs_lt.mpr hs).le)
    have hder := (eqn_deriv heδ ht'').scomp t ((hasDerivAt_id t).div_const δ)
    rw [smul_smul, div_mul_cancel₀ _ hd.ne', one_smul] at hder
    rw [hrep t ht']
    exact hder.congr_of_eventuallyEq heq

end
end FourCycles.Flow
