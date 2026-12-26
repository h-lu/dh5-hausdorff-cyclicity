module

public import Solution.SkyOrbit
public import Solution.JetLimits

/-! ### Variational equations of the upper transition -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Sky

def error (p : Params) (c s : ℝ) := s*(quad p c s-lin p c s)+h p c*quad p c s
def Fr (p : Params) (c s r : ℝ) := Real.exp r*error p c s / den p c s r ^ 2
def Frr (p : Params) (c s r : ℝ) :=
  Fr p c s r*((lin p c s-Real.exp r*quad p c s)/den p c s r)

def out (p : Params) (c M : ℝ) := Scalar.transfer (F p c) (-M) M

variable {p : Params} {c M : ℝ} {Γ : Orbit} (g : GSimple p c)
include g

omit g in
theorem den_d (p : Params) (c s r : ℝ) :
    HasDerivAt (den p c s) (Real.exp r*quad p c s) r :=
  ((Real.hasDerivAt_exp r).mul_const _).const_add _

theorem first (s r : ℝ) : HasDerivAt (F p c s) (Fr p c s r) r := by
  have hn := speed g s r
  have hn' : HasDerivAt (num p c s) (-(s*Real.exp r)) r := by
    convert! ((Real.hasDerivAt_exp r).const_mul s).const_sub (-s-h p c) using 1
  convert! hn'.div (den_d p c s r) hn.ne' using 1
  unfold Fr
  congr 1
  unfold error num den
  ring

theorem second (s r : ℝ) : HasDerivAt (Fr p c s) (Frr p c s r) r := by
  have hn := speed g s r
  convert! ((Real.hasDerivAt_exp r).mul_const (error p c s)).div
    ((den_d p c s r).pow 2) (pow_ne_zero 2 hn.ne') using 1
  rw [Frr,Fr,Pi.pow_apply]
  field_simp
  unfold den
  ring

theorem effect (hc : marked (normalField p) 0 Γ) (hm : 0 < M) :
    Scalar.Effect (normalField p) (point p c) (-M) M (graph p c Γ)
      (fun s => Fr p c s (graph p c Γ s)) (fun s => Frr p c s (graph p c Γ s))
      (out p c M) :=
  Scalar.effects (frame g) (regular g).contDiffOn
    (fun t _ => ⟨mem_univ _,ode g hc t⟩)
    (fun _ _ => mul_pos (sub_pos.mpr (neg_lt_self hm)) (inv_pos.mpr (speed g _ _)))
    (fun _ _ => Eventually.of_forall (first g _)) (fun _ _ => second g _ _)

theorem second_le (s r : ℝ) : |Frr p c s r| ≤ |Fr p c s r| := by
  rw [Frr,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_div,abs_of_pos (speed g s r),div_le_iff₀ (speed g s r),one_mul]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (nonneg _ _ _),
    abs_of_pos (mul_pos (Real.exp_pos _) (positive g _))]; rfl)

theorem Fr_le (s r : ℝ) :
    |Fr p c s r| ≤ |error p c s| / (Real.exp r*quad p c s^2) := by
  have hq := positive g s
  have h₁ := speed g s r
  rw [Fr,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (sq_pos_of_pos h₁),
    div_le_div_iff₀ (sq_pos_of_pos h₁) (by positivity)]
  have ht : Real.exp r*quad p c s ≤ den p c s r := le_add_of_nonneg_left (nonneg _ _ _)
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht 2) (abs_nonneg (error p c s))]

end DH5.Line.Sky
end
