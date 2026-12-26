module

public import Solution.RadialLimit
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! ### Analytic continuation of the mark in the original coefficient space -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
open scoped ContDiff
namespace DH5

theorem tr_cont : Continuous (fun q : QuadField × Point => tr q.1 q.2) := by
  have h (v : Point) : Continuous (fun q : QuadField × Point => q.1.fderivCLM q.2 v) :=
    cont_fderiv_eval.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  simp only [tr_eq]
  exact (h _).fst.add (h _).snd

theorem jac_cont : Continuous (fun q : QuadField × Point => jac q.1 q.2) := by
  have h (v : Point) : Continuous (fun q : QuadField × Point => q.1.fderivCLM q.2 v) :=
    cont_fderiv_eval.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  simp only [jac_eq,det2]
  exact ((h _).fst.mul (h _).snd).sub ((h _).snd.mul (h _).fst)

@[simp] theorem base_zero : base.eval m₀ = 0 := by ext <;> norm_num [base,m₀,QuadField.eval]
@[simp] theorem tr_base : tr base m₀ = 2 := by norm_num [tr_eq]
@[simp] theorem jac_base : jac base m₀ = 1 := by norm_num [jac_eq,det2]

theorem mark_germ :
    ∃ M : QuadField → Point, M base = m₀ ∧ AnalyticAt ℝ M base ∧
    (∀ᶠ X in 𝓝 base, X.eval (M X) = 0) ∧
    (∀ᶠ q : QuadField × Point in 𝓝 (base,m₀), q.1.eval q.2 = 0 ↔ M q.1 = q.2) := by
  let f := fun q : QuadField × Point => q.1.eval q.2
  have hc : ContDiffAt ℝ ω f (base,m₀) := (QuadField.contDiff_eval ω).contDiffAt
  have hd : HasFDerivAt base.eval
      (fderiv ℝ f (base,m₀) ∘L .inr ℝ QuadField Point) m₀ :=
    (hc.differentiableAt (by simp)).hasFDerivAt.comp m₀ (hasFDerivAt_prodMk_right base m₀)
  have hi : (fderiv ℝ f (base,m₀) ∘L .inr ℝ QuadField Point).IsInvertible := by
    rw [hd.unique (base.hasFDerivAt_eval m₀)]
    refine ⟨ContinuousLinearEquiv.refl ℝ Point,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    exact (base_linear v).symm
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt,?_,?_⟩
  · exact (hc.eventually_apply_implicitFunction hn hi).mono fun _ he => he.trans base_zero
  · simpa only [f,base_zero] using hc.eventually_apply_eq_iff_implicitFunction hn hi

theorem source_continuation :
    ∃ M : QuadField → Point, M base = m₀ ∧ AnalyticAt ℝ M base ∧
      ∀ᶠ X in 𝓝 base, source X (M X) := by
  obtain ⟨M,hM,ha,h₀,h₁⟩ := mark_germ
  have hm : Tendsto M (𝓝 base) (𝓝 m₀) := hM ▸ ha.continuousAt.tendsto
  have hc := tendsto_id.prodMk_nhds hm
  have ht : ∀ᶠ X in 𝓝 base, 0 < tr X (M X) :=
    ((tr_cont.tendsto _).comp hc).eventually (lt_mem_nhds (by simp))
  have hj : ∀ᶠ X in 𝓝 base, 0 < jac X (M X) :=
    ((jac_cont.tendsto _).comp hc).eventually (lt_mem_nhds (by simp))
  have hlocal : ∀ᶠ X in 𝓝 base, (M X).1^2 + ((M X).2 - 1)^2 < 1/16 := by
    have hf : Continuous (fun m : Point => m.1^2+(m.2-1)^2) := by fun_prop
    exact ((hf.tendsto _).comp hm).eventually (gt_mem_nhds (by norm_num [m₀]))
  let K := Icc ((-1:ℝ),(1:ℝ)/2) (1,3/2)
  have hK : IsCompact K := isCompact_Icc
  have hu : ∀ᶠ X in 𝓝 base, ∀ z ∈ K, X.eval z = 0 → M X = z := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    by_cases he : base.eval z = 0
    · have hpos : 0 < z.2 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1.2
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      simp [base,QuadField.eval] at hx hy
      have hz' : z = m₀ := by
        apply Prod.ext
        · exact hx.resolve_right hpos.ne'
        · change z.2 = 1
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show z.2 * (z.2-1) = 0 by
            linarith only [hy])).resolve_left hpos.ne')
      subst z
      exact h₁.mono fun _ h => h.mp
    · have hf := (QuadField.contDiff_eval 1).continuous.tendsto (base,z)
      exact (hf.eventually_ne he).mono fun _ h' h'' => (h' h'').elim
  refine ⟨M,hM,ha,?_⟩
  filter_upwards [h₀,ht,hj,hlocal,hu] with X hz ht' hj' hl hu'
  refine ⟨⟨hz,hl⟩,fun z h => (hu' z ?_ h.1).symm,ht',hj'⟩
  change (-1 ≤ z.1 ∧ 1/2 ≤ z.2) ∧ z.1 ≤ 1 ∧ z.2 ≤ 3/2
  have hh := h.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> nlinarith only [hh,sq_nonneg z.1,sq_nonneg (z.2-1)]

theorem source.unique {X : QuadField} {m n : Point} (hm : source X m) (hn : localZero X n) :
    n = m := hm.2.1 n hn

theorem eventually_ball {P : QuadField → Prop} (h : ∀ᶠ X in 𝓝 base, P X) :
    ∃ η > 0, ∀ X : QuadField, ‖X-base‖ < η → P X := by
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨η,hη,fun X hx => hh (by rwa [dist_eq_norm])⟩

end DH5
end
