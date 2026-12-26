module

public import Solution.WindowRows

/-! ### Quantitative nondegeneracy and the projective slope in the original axes -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

def Axes.den (B : Axes) (s : ℝ*) := B.l-s*B.j
def Axes.slope (B : Axes) (s : ℝ*) := (s*B.i-B.k)/B.den s

namespace Adapted
variable {X : Phys} {P : Model} {B : Axes} {w : ℝ*} {q : ℝ}
    (e : Adapted X P B w q)
include e
variable {s t : ℝ*}

theorem condition : Bdd (P.e/B.det) := by
  have h₁ := e.rx 0 1
  have h₂ := e.ty 0 1
  have ha : X.b*B.det = -w*(P.e*B.l^2+B.j^2) := by
    dsimp [Axes.r,Axes.t,Phys.lin,Phys.aux] at h₁ h₂
    unfold Axes.det
    linear_combination B.l*h₁-B.j*h₂
  have h₀ := e.model.pos
  have hl := e.axes.2.2.2
  have hne := e.time.ne one_ne_zero
  have hs := hl.ne one_ne_zero
  apply Bdd.of_abs (y := X.b/(w*B.l^2)) _ (e.phys.b.div (e.time.mul (hl.pow 2))
    (by norm_num)).bdd
  rw [abs_div,abs_div,div_le_div_iff₀ (abs_pos.mpr e.ne)
    (abs_pos.mpr (mul_ne_zero hne (pow_ne_zero 2 hs))),← abs_mul,← abs_mul,ha,
    neg_mul,abs_neg,mul_left_comm,abs_mul,abs_mul w,abs_of_nonneg (show 0 ≤ P.e*B.l^2 by positivity),
    abs_of_nonneg (show 0 ≤ P.e*B.l^2+B.j^2 by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)

theorem den (hs : Bdd s) : Lim (B.den s) 1 := by
  have h := e.axes.2.1.mul_bdd hs
  rw [mul_comm] at h
  simpa only [sub_zero] using! e.axes.2.2.2.sub h

theorem slope (hs : Bdd s) : Lim (B.slope s) 0 := by
  have h := e.axes.1.mul_bdd hs
  rw [mul_comm] at h
  simpa only [sub_zero,zero_div] using! (h.sub e.axes.2.2.1).div (e.den hs) one_ne_zero

theorem slope_val (hs : Bdd s) :
    B.t 1 (B.slope s) = s*B.r 1 (B.slope s) ∧
    B.r 1 (B.slope s) = B.det/B.den s := by
  have h := (e.den hs).ne one_ne_zero
  unfold Axes.t Axes.r Axes.slope Axes.det
  constructor <;> field_simp <;> unfold Axes.den <;> ring

theorem slope_inj (hs : Bdd s) (ht : Bdd t) {d : ℝ*}
    (h : Tiny d (s-t)) : Tiny d (B.slope s-B.slope t) := by
  have h₁ := e.den hs
  have h₂ := e.den ht
  have he : B.slope s-B.slope t = (s-t)*B.det/B.den s/B.den t := by
    have hn := h₁.ne one_ne_zero
    have hm := h₂.ne one_ne_zero
    unfold Axes.slope Axes.det
    field_simp
    unfold Axes.den; ring
  rw [he]
  exact ((h.mul e.det).div h₁ one_ne_zero).div h₂ one_ne_zero
end Adapted

end DH5.Window
end
