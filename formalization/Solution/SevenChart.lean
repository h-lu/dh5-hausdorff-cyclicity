module

public import Solution.SevenAnalytic

/-! ### The slice transformation near the base and control of the mark -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Seven

open scoped ContDiff

def linear (X : QuadField) (b : ℝ) := matrix (shear X b) (factor X b)

def translation (X : QuadField) (b : ℝ) := -(linear X b (pivot X b))

@[simp] theorem linear_base : linear base 0 = ContinuousLinearMap.id ℝ Point := by
  apply ContinuousLinearMap.ext
  intro p; simp [linear]
@[simp] theorem translation_base : translation base 0 = 0 := by
  simp [translation]

theorem change {X : QuadField} {b : ℝ}
    (hh : height X b = 0) (hn : X.p11 ≠ 0) (hn' : denom X b ≠ 0)
    (hw : 0 < weight X b) (hd : 0 < factor X b) (p : Point) :
    (subfield X b).eval (translation X b + linear X b p) = weight X b • linear X b (X.eval p) := by
  have hx : (lin X b (0,1)).1 = 0 := by
    dsimp [lin,pivot,QuadField.fderivCLM_apply]; field_simp; ring
  have hy : (lin X b (1,0)).2 = shear X b * denom X b := (div_mul_cancel₀ _ hn').symm
  have hz : (lin X b (0,1)).2 ≠ 0 := fun he => hw.ne' (by simp [weight,he])
  have ht : weight X b * (lin X b (0,1)).2 = -1 := by rw [weight,neg_mul,inv_mul_cancel₀ hz]
  rw [translation,neg_add_eq_sub,← map_sub]
  have he := transform (X := X) (p := pivot X b) (s := shear X b) (w := weight X b)
    hd.ne' rfl hh hx hy ht (p-pivot X b)
  rw [add_sub_cancel] at he
  exact he

variable {b : QuadField → ℝ}

theorem chart (ha : AnalyticAt ℝ b base) (hb : b base = 0)
    (hh : ∀ᶠ X in 𝓝 base, height X (b X) = 0) :
    AnalyticAt ℝ (fun X => subfield X (b X)) base ∧
    AnalyticAt ℝ (fun X => translation X (b X)) base ∧
    AnalyticAt ℝ (fun X => linear X (b X)) base ∧
    AnalyticAt ℝ (fun X => weight X (b X)) base ∧
    ∀ᶠ X in 𝓝 base, Bijective (linear X (b X)) ∧ 0 < weight X (b X) ∧
      (∀ p, (subfield X (b X)).eval (translation X (b X) + linear X (b X) p) =
        weight X (b X) • linear X (b X) (X.eval p)) ∧
      ∀ m, localZero X m → localZero (subfield X (b X))
        (translation X (b X) + linear X (b X) m) := by
  have hi : AnalyticAt ℝ (fun X => X) base := analyticAt_id
  have hp := pivot_analytic hi ha rfl
  obtain ⟨hn,hs,_⟩ := analytic_data hi ha rfl hb
  obtain ⟨hw,hd⟩ := scale_analytic ha hb
  have hL : AnalyticAt ℝ (fun X => linear X (b X)) base := matrix_analytic hs hd
  have ht : AnalyticAt ℝ (fun X => translation X (b X)) base :=
    ((hL.contDiffAt (n := ω)).clm_apply hp.contDiffAt).analyticAt.neg
  have h₁ : 0 < weight base (b base) := by simp [hb]
  have h₂ : 0 < factor base (b base) := by simp [hb]
  refine ⟨coeff_analytic hp hs hd hw h₂.ne',ht,hL,hw,?_⟩
  obtain ⟨M,hM,hA,hS⟩ := source_continuation
  let Z := fun X => translation X (b X) + linear X (b X) (M X)
  have hZ : AnalyticAt ℝ Z base :=
    ht.add (((hL.contDiffAt (n := ω)).clm_apply hA.contDiffAt).analyticAt)
  have hZ' : Z base = m₀ := by simp [Z,hb,hM]
  have hc : Continuous (fun m : Point => m.1^2+(m.2-1)^2) := by fun_prop
  have hu := (hc.tendsto (Z base)).comp hZ.continuousAt.tendsto
  have hk := hu.eventually_lt_const (show (Z base).1^2+((Z base).2-1)^2 < 1/16 by
    rw [hZ']; norm_num [m₀])
  have hv : Tendsto (fun X : QuadField => X.p11) (𝓝 base) (𝓝 base.p11) :=
    (continuous_coef 4).tendsto _
  filter_upwards [hh,hS,hk,hv.eventually_ne (show base.p11 ≠ 0 by simp [base]),
    hn.continuousAt.tendsto.eventually_ne (show denom base (b base) ≠ 0 by simp [hb]),
    hw.continuousAt.tendsto.eventually_const_lt h₁,hd.continuousAt.tendsto.eventually_const_lt h₂]
    with X hX hM' hu' h₃ h₄ h₅ h₆
  have he := change hX h₃ h₄ h₅ h₆
  refine ⟨matrix_bij _ h₆.ne',h₅,he,fun m hm => ?_⟩
  refine ⟨by rw [he,hm.1,map_zero,smul_zero],?_⟩
  rw [hM'.unique hm]
  exact hu'

end DH5.Seven
end
