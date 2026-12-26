module

public import Solution.RightLong

/-! ### Motion on the right part of the lower boundary -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

def graph (p : Params) (c : ℝ) (Γ : Orbit) (t : ℝ) :=
  bottom p c Γ (Real.exp t)/ρ t

structure At (p : Params) (c : ℝ) (Γ : Orbit) (t : ℝ) : Prop where
  gs : GSimple p c
  mark : marked (normalField p) 0 Γ
  span : Within p c Γ (Real.exp t)

variable {p : Params} {c t a b M : ℝ} {Γ : Orbit}
namespace At
variable (e : At p c Γ t)
include e

theorem low_eq :
    low p c Γ (Real.exp t) ∈ Γ ∧ x p c (low p c Γ (Real.exp t)) = Real.exp t ∧
      0 < dx p c (low p c Γ (Real.exp t)) := lower e.gs e.mark e.span

omit e in
theorem height (p : Params) (c : ℝ) (Γ : Orbit) (t : ℝ) : ρ t*graph p c Γ t = y p c (low p c Γ (Real.exp t)) :=
  mul_div_cancel₀ _ (ρp t).ne'

theorem pos : 0 < graph p c Γ t :=
  div_pos (barrier e.mark e.gs.2.2.2.2.ne' (Or.inl e.gs.1) e.low_eq.1) (ρp _)

theorem eq : point p c 1 t (graph p c Γ t) = low p c Γ (Real.exp t) := by
  rw [point,one_mul,height p c Γ t]
  exact bottom_hit e.gs e.mark e.span

theorem hit : point p c 1 t (graph p c Γ t) ∈ Γ := e.eq.symm ▸ e.low_eq.1

theorem velocity : V (coeff p c 1) t (graph p c Γ t) =
    v t^2 * dx p c (low p c Γ (Real.exp t)) := by
  rw [← horiz e.gs (by norm_num : (1:ℝ)^2 = 1),e.eq]

theorem speed : 0 < V (coeff p c 1) t (graph p c Γ t) := by
  rw [e.velocity]
  exact mul_pos (pow_pos (vp _) _) e.low_eq.2.2

theorem ode : HasDerivAt (graph p c Γ) (F (coeff p c 1) t (graph p c Γ t)) t := by
  have he := (bottom_deriv e.gs e.mark e.span).comp t (Real.hasDerivAt_exp t)
  let z := low p c Γ (Real.exp t)
  have hy : dy p c z = Real.exp t*(ρ t*graph p c Γ t)+h p c := by
    rw [show z = _ from e.eq.symm,Lane.normal e.gs,one_mul]
  have h₁ := Lane.height p c 1 t
  rw [neg_mul,one_mul] at h₁
  convert! he.fun_div (ρ_d t) (ρp t).ne' using 1
  rw [F,e.velocity]
  change (_ - _) = ((dy p c z/dx p c z * _)*_ - bottom p c Γ (Real.exp t)*_) / _
  rw [hy,show bottom p c Γ (Real.exp t) = ρ t*graph p c Γ t from (height p c Γ t).symm]
  have hv : 0 < dx p c z := e.low_eq.2.2
  have h₂ := ρp t
  have h₃ := vp t
  rw [v,Real.exp_neg] at h₁ ⊢
  unfold z at hv ⊢
  field_simp
  field_simp at h₁
  linear_combination -Real.exp t*h₁

theorem interval (ha : At p c Γ a) (ht : b ∈ Icc a t) : At p c Γ b := by
  obtain ⟨u,hu,hu'⟩ := ha.span.1
  obtain ⟨w,hw,hw'⟩ := e.span.2
  exact ⟨e.gs,e.mark,⟨u,hu,hu'.trans_le (Real.exp_le_exp.mpr ht.1)⟩,
    w,hw,(Real.exp_le_exp.mpr ht.2).trans_lt hw'⟩

theorem chord {α : ℝ} (ha : At p c Γ a) (hb : At p c Γ b)
    (ht : t ∈ Icc a b)
    (hu : graph p c Γ a ≤ slant α (h p c) a) (hv : graph p c Γ b ≤ slant α (h p c) b) :
    ρ t*graph p c Γ t ≤ 1+α*(Real.exp t+h p c) := by
  have hh {r : ℝ} (hr : At p c Γ r) (hr' : graph p c Γ r ≤ slant α (h p c) r) :
      dy p c (low p c Γ (Real.exp t))*(Real.exp r-Real.exp t) ≤
      dx p c (low p c Γ (Real.exp t))*(1+α*(Real.exp r+h p c)-ρ t*graph p c Γ t) := by
    have he := support e.gs e.mark e.low_eq.1 (Or.inl hr.low_eq.1)
    rw [hr.low_eq.2.1,e.low_eq.2.1,← height p c Γ t,← height p c Γ r] at he
    rw [← slant_eq]
    exact he.trans (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hr' (ρp _).le) le_rfl) e.low_eq.2.2.le)
  apply le_of_mul_le_mul_left _ e.low_eq.2.2
  rcases le_total (dy p c (low p c Γ (Real.exp t))) (α*dx p c (low p c Γ (Real.exp t)))
    with h|h
  · linarith only [hh ha hu,mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (Real.exp_le_exp.mpr ht.1))]
  linarith only [hh hb hv,mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (Real.exp_le_exp.mpr ht.2))]

end At

end DH5.Line.Outward
end
