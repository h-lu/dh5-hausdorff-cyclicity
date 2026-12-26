module

public import Solution.LaneSlope

/-! ### The drift and its derivative along the projected orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

structure Shadow (q : Data) (u T : ℝ) (r w : ℝ → ℝ) (ω : ℝ) (y : ℝ → ℝ) : Prop
    extends Narrow q u T r w ω, Projected q T r y ω where
  end_pos : 0 < P q (y T)
  accuracy : |Real.log (V q (r T) (w T))-Real.log (P q (y T))| ≤ Ew (-0.01) T

namespace Shadow
variable {q : Data} {u T t ω : ℝ} {r w y : ℝ → ℝ} (e : Shadow q u T r w ω y)
include e

theorem near (ht : t ∈ Icc 0 T) : |y t-r t| ≤ 1/10 := by
  have hh := e.small
  unfold cap at hh
  exact ((e.close _ ht).bound ht.1 (by norm_num)).trans (by linarith only [hh])

theorem pdiff (ht : t ∈ Icc 0 T) :
    Env t (P q (y t)-P q (r t)) (2880*ω*offset q (r 0)) (-0.2) ∧
    Env t (P₁ q (y t)-P₁ q (r t)) (5760*ω*offset q (r 0)) (-0.2) := by
  have h := ((e.drift ht).mul (e.close _ ht)).rate ht.1
    (by norm_num : (0.002:ℝ)+ -0.25 ≤ -0.2)
  have h₀ : 0 ≤ offset q (r t) := by unfold offset; positivity
  rw [Env,abs_mul,abs_of_nonneg h₀] at h
  obtain ⟨h₁,h₂⟩ := drift_diff q (e.near ht)
  rw [Env,Env]
  constructor <;> linarith only [h,h₁,h₂]

theorem first (ht : t ∈ Icc 0 T) : |P₁ q (y t)| ≤ 0.001 := by
  have he := (drift_diff q (e.near ht)).2
  have hh := (e.strip _ ht).P.2.1
  have hm := mul_le_mul (e.offset_le ht) (e.near ht) (abs_nonneg _) (by norm_num [tiny])
  unfold tiny at hm hh
  linarith only [he,hm,hh,abs_sub_abs_le_abs_sub (P₁ q (y t)) (P₁ q (r t))]

theorem positive (ht : t ∈ Icc 0 T) : 0 < P q (y t) := by
  by_contra! h
  let g := fun s => P q (y s)
  have hp : 0 < g T := e.end_pos
  have hc : ContinuousOn g (Icc t T) := fun s hs =>
    ((P_d q _).comp _ (e.ode s ⟨ht.1.trans hs.1,hs.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc ht.2 hc (show 0 ∈ Icc (g t) (g T) from ⟨h,hp.le⟩)
  have hh := Core.upper_exp (u := fun r => g r^2) (K := 1) hs.2 (by
    intro r hr
    have hi : r ∈ Icc 0 T := ⟨ht.1.trans (hs.1.trans hr.1),hr.2⟩
    refine ⟨_,((P_d q _).comp _ (e.ode _ hi)).fun_pow 2,?_⟩
    dsimp only [g]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (e.first hi)).1 (sq_nonneg (P q (y r))),
      sq_nonneg (P q (y r))])
  rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul] at hh
  exact (sq_pos_of_ne_zero hp.ne').not_ge hh

theorem log_d (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => Real.log (P q (y s))) (-P₁ q (y t)) t := by
  have hp := e.positive ht
  convert! ((P_d q _).comp t (e.ode t ht)).log hp.ne' using 1
  rw [comp_apply]; field_simp

theorem dec (ht : t ∈ Icc 0 T) : y t ≤ y 0 ∧ y T ≤ y t := by
  constructor
  · exact Core.dec ht.1 (fun s hs => ⟨_,e.ode s ⟨hs.1,hs.2.trans ht.2⟩,
      neg_nonpos.mpr (e.positive ⟨hs.1,hs.2.trans ht.2⟩).le⟩)
  exact Core.dec ht.2 (fun s hs => ⟨_,e.ode s ⟨ht.1.trans hs.1,hs.2⟩,
    neg_nonpos.mpr (e.positive ⟨ht.1.trans hs.1,hs.2⟩).le⟩)

theorem start_off : |y 0-r 0| ≤ 480*ω :=
  (e.close _ (left_mem_Icc.mpr e.duration.le)).at_zero

end Shadow

end DH5.Line.Lane
end
