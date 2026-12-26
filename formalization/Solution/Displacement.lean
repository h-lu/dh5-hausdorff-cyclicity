module

public import Solution.RightBound

/-! ### A relative estimate for displacements with a constant forcing term -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Track

structure Shift (d e k j f g : ℝ → ℝ) (D T b : ℝ) : Prop where
  time : 0 ≤ T
  width : 0 < b
  actual : ∀ t ∈ Icc 0 T, HasDerivAt d (k t*d t+D*f t) t
  model : ∀ t ∈ Icc 0 T, HasDerivAt e (j t*e t+D*g t) t
  small : ∀ t ∈ Icc 0 T, |k t| ≤ 1/32 ∧ |j t| ≤ 1/32 ∧ |g t| ≤ 32
  increasing : ∀ t ∈ Icc 0 T, e 0 ≤ e t ∧ 0 < j t*e t+D*g t
  errors : ∀ t ∈ Icc 0 T, |k t-j t| ≤ Track.decay b t ∧ |f t-g t| ≤ Track.decay b t
  large : 1 ≤ e T
  terminal : |d T-e T| ≤ Track.decay b T

namespace Shift

variable {d e k j f g : ℝ → ℝ} {D T b : ℝ}

def scale (e : ℝ → ℝ) (D t : ℝ) := e t+2*|e 0|+1024*|D|

variable (h : Shift d e k j f g D T b)
include h

theorem control {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < scale e D t ∧ |e t|+|D| ≤ scale e D t ∧
    |j t*e t + D*g t| ≤ scale e D t/16 := by
  have he : |e t| ≤ e t+2*|e 0| := by
    have h₀ := h.increasing _ ht
    exact abs_le.mpr ⟨by linarith only [h₀.1,neg_le_abs (e 0)],by linarith only [abs_nonneg (e 0)]⟩
  have ha : |j t*e t+D*g t| ≤ scale e D t/16 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    unfold scale
    linarith only [he,abs_nonneg (e t),abs_nonneg D,
      mul_le_mul_of_nonneg_right (h.small _ ht).2.1 (abs_nonneg (e t)),
      mul_le_mul_of_nonneg_left (h.small _ ht).2.2 (abs_nonneg D)]
  exact ⟨by linarith only [ha,abs_pos.mpr (h.increasing _ ht).2.ne'],
    by unfold scale; linarith only [he,abs_nonneg D],ha⟩

theorem bound :
    |d 0-e 0| ≤ 16*b*(3*|e 0|+1024*|D|) := by
  let H := scale e D
  let v := fun t => (d t-e t)/H t
  let w := fun t => j t*e t+D*g t
  let F := fun t => (k t-w t/H t)*v t + ((k t-j t)*e t+D*(f t-g t))/H t
  have hh (t) (ht : t ∈ Icc 0 T) : 0 < H t := (h.control ht).1
  have hv : |v 0| ≤ 16*b := by
    apply Track.signed (f := F) h.time h.width
    · intro t ht
      have hn := hh t ht
      have ha : HasDerivAt H (w t) t :=
        ((h.model _ ht).add_const (2*|e 0|)).add_const (1024*|D|)
      convert! ((h.actual t ht).sub (h.model t ht)).fun_div ha hn.ne' using 1
      simp only [F,v,Pi.sub_apply,w]; field_simp; ring
    · intro t ht
      have hn := hh t ht
      have hb : |w t/H t| ≤ 1/16 := by
        rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
        linarith only [show |w t| ≤ H t/16 from (h.control ht).2.2]
      have ha : |k t-w t/H t| ≤ 1/8 :=
        (abs_sub _ _).trans (by linarith only [(h.small _ ht).1,hb])
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      apply add_le_add (by linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg (v t))])
      rw [abs_div,abs_of_pos hn,div_le_iff₀ hn]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      linarith only [mul_le_mul_of_nonneg_right (h.errors _ ht).1 (abs_nonneg (e t)),
        mul_le_mul_of_nonneg_left (h.errors _ ht).2 (abs_nonneg D),
        mul_le_mul_of_nonneg_left (show |e t|+|D| ≤ H t from (h.control ht).2.1)
          (decay_pos h.width t).le]
    have ht : 1 ≤ H T := by unfold H scale; linarith only [h.large,abs_nonneg (e 0),abs_nonneg D]
    unfold v
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le ht)]
    exact ((div_le_self (abs_nonneg _) ht).trans h.terminal).trans
      (decay_mono (by linarith only [h.width]) _)
  change |(d 0-e 0)/H 0| ≤ _ at hv
  have ht := hh 0 (left_mem_Icc.mpr h.time)
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht] at hv
  apply hv.trans
  exact mul_le_mul_of_nonneg_left (by unfold H scale; linarith only [le_abs_self (e 0)])
    (mul_nonneg (by norm_num) h.width.le)

end Shift

end DH5.Guide
end
