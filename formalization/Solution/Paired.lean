module

public import Solution.FiniteTest

/-! ### The strict cubic comparison for every nonattracting sequence at the zero endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Exterior

structure Compared (p : Params) (C : Orbit) (u : Cuts) (z m : ℝ → ℝ) : Prop
    extends Middle p C u z m where
  nonattracting : 1 ≤ floquetMultiplier (normalField p) C
  height : Upper.W C u.b ≤ 1
  gap : jump p C u.t ≤ 1
  arrival : G p u.r/2 ≤ u.arrival p C

namespace Compared
variable {p : Params} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}
  (e : Compared p C u z m)
include e

theorem pos_arrival : 0 < u.arrival p C := (half_pos e.joined.sharp).trans_le e.arrival

theorem test' : u.arrival p C ≤ deriv m u.X * u.speed C :=
  e.test e.pos_arrival e.nonattracting

theorem sharp_bound : 100000000000 * G p u.r * u.l^2 ≤ Bottom.factor p * (-G p u.l) := by
  have h₁ := e.joined.speed_bounds
  have h₂ := e.arrival.trans e.test'
  have h₃ := mul_le_mul_of_nonneg_left h₁.2 (neg_nonneg.mpr e.neg.le)
  have h₄ := mul_le_mul_of_nonneg_right e.tiny e.joined.far.le
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₂ (sq_nonneg u.l),
    mul_nonneg e.joined.sharp.le (sq_nonneg u.l)]

theorem flat : G p u.r ≤ Bottom.factor p := by
  have hf := e.cross.1.trans_le e.cross.2.1
  have hh := (neg_le_abs _).trans (e.joined.absolute (left_mem_Icc.mpr e.joined.order.le)).1
  have ht : -G p u.l ≤ u.l^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right e.joined.precision.2 (sq_nonneg u.l),sq_nonneg u.l]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos e.joined.pos)
  linarith only [e.sharp_bound,mul_le_mul_of_nonneg_left ht hf.le,
    mul_nonneg e.joined.sharp.le (sq_nonneg u.l)]

theorem paired : (row p u.l u.r).Strict := by
  have hs := e.joined.pos
  have ht := e.joined.sharp
  have hh := e.sharp_bound.trans (mul_le_mul_of_nonneg_right e.joined.floor e.joined.far.le)
  have hw := pow_le_pow_left₀ e.joined.ends.hp.le e.joined.weights.2.1 3
  apply e.joined.paired e.height e.gap
  simp only [row]
  linarith only [mul_le_mul_of_nonneg_right hh hs.le,mul_le_mul_of_nonneg_left hw ht.le,
    mul_nonneg ht.le (pow_nonneg hs.le 3)]

end Compared

namespace Series
variable {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts} (h : Series p C u)
include h

theorem compared : ∃ z m : ℕ → ℝ → ℝ, ∀ᶠ i in atTop,
    Compared (p i) (C i) (u i) (z i) (m i) := by
  obtain ⟨z,m,hm⟩ := h.finite
  have hh := h.data
  have hj := (Center.limits hh.bad.toSequence hh.cubic hh.bounds).1
  refine ⟨z,m,?_⟩
  filter_upwards [hm,hh.right.height.eventually_lt_const one_pos,hj.eventually_lt_const one_pos,
    hh.limits.1.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with i hi hw hk hs
  refine ⟨hi,hh.bad.multiplier i,hw.le,hk.le,?_⟩
  change 1/2 < (u i).arrival (p i) (C i)/G (p i) (u i).r at hs
  rw [lt_div_iff₀ hi.joined.sharp] at hs
  linarith only [hs]

theorem paired : ∀ᶠ i in atTop, (row (p i) (u i).l (u i).r).Strict := by
  obtain ⟨_,_,hm⟩ := h.compared
  exact hm.mono fun _ hi => hi.paired

end Series

end DH5.Infinity
end
