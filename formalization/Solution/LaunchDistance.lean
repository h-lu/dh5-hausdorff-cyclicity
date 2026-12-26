module

public import Solution.LaunchOrder

/-! ### Transferring both saddle separations to the lower sections -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k B ε c j y : ℝ} (S : Setup k)

def output (c ε j z : ℝ) :=
  S.L.foot S.J (c,ε^2,0) j (S.launch (c,ε^2,0) j z)

def change (c ε j y : ℝ) := S.output c ε j y-S.output c ε j (S.start ε)

theorem output_left (c ε z : ℝ) : S.output c ε (-1) z = S.L.enter S.J (c,ε^2,0) z := by
  rw [output,launch_left,enter]

theorem output_right (c ε z : ℝ) : S.output c ε 1 z = S.L.foot S.J (c,ε^2,0) 1 z := by
  rw [output,launch_right]

variable {S}
namespace Window
variable (h : S.Window B ε c 0) (p : S.Spaced B ε)
include h p

theorem first_separation (hj : sense j) (hy : y ∈ Icc (S.middle ε) (finish B ε)) :
    let t := S.launch (c,ε^2,0) j y
    (1/S.K j)*(S.L.h/4)*decay (2*S.L.rate j*ε^2) t S.J.Z ≤ S.change c ε j y ∧
      S.change c ε j y ≤ S.K j*(4*S.L.h)*decay (S.L.rate j/2*ε^2) t S.J.Z := by
  have hz := (p.order.1.trans p.order.2).le
  obtain ⟨u,hu⟩ := h.start_path hj hz
  obtain ⟨v,hv⟩ := h.start_path hj hy.2
  obtain ⟨hl,hh⟩ := h.first_close p hj hy hu
  have hs := (S.ramp j hj).separate (h.ramp j hj) hu hv hl hh
  obtain ⟨α,hα,he⟩ := (h.regular j hj).shift (h.landed hj hz) (h.landed hj hy.2)
  dsimp only at he hs
  unfold change output foot
  rw [he]
  have hk := S.K_pos j hj
  have ht := S.positive
  have ha := (one_div_pos.mpr hk).trans_le hα.1
  have hp := lt_of_lt_of_le (mul_pos (show 0 < S.L.h/4 by positivity) (Real.exp_pos _)) hs.1
  constructor
  · rw [mul_assoc]
    exact mul_le_mul hα.1 hs.1 (by unfold decay; positivity) ha.le
  rw [mul_assoc]
  exact mul_le_mul hα.2 hs.2 hp.le hk.le

theorem right_lower :
    (1/S.K 1)*(S.L.h/4)*Real.exp (-(2*S.L.rate 1)*B) ≤
      S.change c ε 1 (finish B ε) := by
  have hs := h.first_separation p (.inl rfl : sense 1) (right_mem_Icc.mpr p.order.2.le)
  have hk := S.K_pos 1 (.inl rfl)
  have ht := S.positive
  have he := h.pos
  have hr := S.γ 1 (.inl rfl)
  refine le_trans ?_ hs.1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [decay,Real.exp_le_exp,launch_right,finish]
  have hu := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) S.Z_neg.le
  have hv : ε^2*(S.J.Z- -B/ε^2) ≤ B := by field_simp; linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_left hv hr.le]

theorem right_upper :
    S.change c ε 1 (S.middle ε) ≤ S.K 1*(4*S.L.h)*
      (Real.exp (-(S.L.rate 1/2)*S.J.Z)*Real.exp (-(S.L.rate 1/2*S.A)/ε)) := by
  have hs := h.first_separation p (.inl rfl : sense 1) (left_mem_Icc.mpr p.order.2.le)
  have hk := S.K_pos 1 (.inl rfl)
  have ht := S.positive
  have he := h.pos
  have hr := S.γ 1 (.inl rfl)
  refine hs.2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [decay,← Real.exp_add,Real.exp_le_exp,launch_right,middle]
  have hu : S.J.Z ≤ ε^2*S.J.Z := by
    simpa using mul_le_mul_of_nonpos_right (pow_le_one₀ he.le h.small.le (n := 2)) S.Z_neg.le
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu he.le]

theorem left_lower :
    (1/S.K (-1))*(S.L.h/4)*Real.exp (-(2*S.L.rate (-1))*(4*S.U))*
      Real.exp (-(2*S.L.rate (-1)*S.A)/ε) ≤ S.change c ε (-1) (S.middle ε) := by
  have hs := h.first_separation p (.inr rfl : sense (-1)) (left_mem_Icc.mpr p.order.2.le)
  have hk := S.K_pos (-1) (.inr rfl)
  have ht := S.positive
  have he := h.pos
  have hr := S.γ (-1) (.inr rfl)
  refine le_trans ?_ hs.1
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [decay,Real.exp_le_exp]
  have hh := (abs_le.mp (h.shift (.inr rfl : sense (-1)) p.order.2.le)).1
  rw [← neg_div,div_le_iff₀ (sq_pos_of_pos he)] at hh
  have hx : ε^2*S.middle ε = -S.A/ε := by unfold middle; field_simp
  have hu := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) S.Z_neg.le
  have hv : ε^2*(S.J.Z-S.launch (c,ε^2,0) (-1) (S.middle ε)) ≤ 4*S.U+S.A/ε := by
    rw [neg_div] at hx
    linarith only [hh,hx,hu]
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [mul_le_mul_of_nonneg_left hv hr.le]

end Window

end DH5.Three.Setup
end
