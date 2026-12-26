module

public import Solution.Motion

/-! ### Comparison of variational derivatives with secants to an invariant solution -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

structure Secant (d e u w k j r s : ℝ → ℝ) (T b : ℝ) : Prop where
  time : 0 ≤ T
  small : 0 < b
  tiny : b ≤ 1/16
  e_ne : ∀ t ∈ Icc 0 T, e t ≠ 0
  w_ne : ∀ t ∈ Icc 0 T, w t ≠ 0
  actual : ∀ t ∈ Icc 0 T, HasDerivAt d (k t * d t) t
  model : ∀ t ∈ Icc 0 T, HasDerivAt e (j t * e t) t
  vari : ∀ t ∈ Icc 0 T, HasDerivAt u ((k t + r t*d t)*u t) t
  speed : ∀ t ∈ Icc 0 T, HasDerivAt w ((j t + s t*e t)*w t) t
  bound : ∀ t ∈ Icc 0 T, |k t+r t*d t| ≤ 1/16 ∧ |j t+s t*e t| ≤ 1/32 ∧
    |j t| ≤ 1/32 ∧ |r t| ≤ 1
  near : ∀ t ∈ Icc 0 T, |k t-j t| ≤ decay b t ∧ |r t-s t| ≤ decay b t
  last : 1/4 ≤ |e T|
  gap : |d T-e T| ≤ decay b T
  rate : |u T/w T-1| ≤ decay b T

namespace Secant
variable {d e u w k j r s : ℝ → ℝ} {T b : ℝ} (h : Secant d e u w k j r s T b)
include h

theorem ratio (t) (ht : t ∈ Icc 0 T) : |d t/e t - 1| ≤ 16*decay b t := by
  rw [← decay_mul]
  apply estimate (u := fun t => d t/e t-1) (f := fun t => (k t-j t)*(d t/e t))
    h.time h.small _ _ _ t ht
  · intro z hz
    have hn := h.e_ne _ hz
    convert! ((h.actual z hz).div (h.model z hz) hn).sub_const 1 using 1
    field_simp
  · intro z hz
    have he := (h.near _ hz).1
    have hp := he.trans ((decay_le h.small.le hz.1).trans h.tiny)
    rw [abs_mul]
    have hh := abs_add_le (d z/e z-1) 1
    rw [sub_add_cancel,abs_one] at hh
    linarith only [he,mul_le_mul_of_nonneg_left hh (abs_nonneg (k z-j z)),
      mul_le_mul_of_nonneg_right hp (abs_nonneg (d z/e z-1)),abs_nonneg (d z/e z-1)]
  have hn := h.e_ne T (right_mem_Icc.mpr h.time)
  rw [show d T/e T-1 = (d T-e T)/e T by rw [sub_div,div_self hn],
    abs_div,div_le_iff₀ (abs_pos.mpr hn),decay_mul]
  linarith only [h.gap,mul_le_mul_of_nonneg_left h.last (decay_pos h.small T).le,decay_pos h.small T]

theorem accuracy :
    |(u 0/w 0-d 0/e 0)/e 0| ≤ 16*(34*b) := by
  let v := fun t => (u t/w t-d t/e t)/e t
  let f := fun t => ((k t+r t*d t)-(j t+s t*e t)-j t)*v t +
    (r t*(d t/e t-1)+(r t-s t))*(d t/e t)
  apply signed (u := v) (f := f) h.time (mul_pos (by norm_num) h.small)
  · intro t ht
    have he := h.e_ne _ ht
    have hw := h.w_ne _ ht
    convert! (((h.vari _ ht).div (h.speed _ ht) hw).sub
      ((h.actual _ ht).div (h.model _ ht) he)).div (h.model _ ht) he using 1
    simp only [f,v,Pi.div_apply,Pi.sub_apply]
    field_simp; ring
  · intro t ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.bound _ ht
    have ha : |(k t+r t*d t)-(j t+s t*e t)-j t| ≤ 1/8 := by
      apply (abs_sub _ _).trans
      apply (add_le_add_left (abs_sub _ _) _).trans
      linarith only [h₁,h₂,h₃]
    have hb : |r t*(d t/e t-1)+(r t-s t)| ≤ 17*decay b t := by
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      linarith only [mul_le_mul_of_nonneg_right h₄ (abs_nonneg (d t/e t-1)),h.ratio t ht,
        (h.near _ ht).2]
    have hc : |d t/e t| ≤ 2 := by
      have hh := abs_add_le (d t/e t-1) 1
      rw [sub_add_cancel,abs_one] at hh
      linarith only [hh,h.ratio t ht,decay_le h.small.le ht.1,h.tiny]
    unfold f
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,decay_mul]
    linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg (v t)),
      mul_le_mul hb hc (abs_nonneg _) (mul_nonneg (by norm_num) (decay_pos h.small t).le)]
  have hn := h.e_ne T (right_mem_Icc.mpr h.time)
  unfold v
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hn),decay_mul,decay_mul]
  linarith only [abs_sub_le (u T/w T) 1 (d T/e T),abs_sub_comm 1 (d T/e T),h.rate,
    h.ratio T (right_mem_Icc.mpr h.time),mul_le_mul_of_nonneg_left h.last (decay_pos h.small T).le,
    decay_pos h.small T]

end Secant

end DH5.Track
end
