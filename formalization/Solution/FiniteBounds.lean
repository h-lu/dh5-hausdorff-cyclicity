module

public import Solution.FiniteArc

/-! ### Exponential derivative bound for the finite part -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart

structure Middle (p : Params) (C : Orbit) (u : Cuts) (z m : ℝ → ℝ) : Prop where
  joined : Joined p C u
  bottom : Bottom.Gate p
  input : Bottom.W C (-Bottom.a) ∈ Bottom.inputs
  speed : 1000000000000000 ≤ deriv u.lower u.b
  leg : FiniteArc p C u z m
  slope : 0 < deriv (along z) u.X ∧ deriv (along z) u.X ≤ 16*u.s*Real.sqrt u.s

theorem exp_lb : 1000000000000000 < Real.exp 65 := by
  have hh := Real.add_one_le_exp 1
  have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) hh 65
  rw [← Real.exp_nat_mul] at hh'
  norm_num at hh'
  linarith only [hh']

namespace Middle
variable {p : Params} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}
  (e : Middle p C u z m)
include e

theorem pos : 0 < deriv u.lower u.b := (by norm_num : (0:ℝ) < 1000000000000000).trans_le e.speed

theorem cross :
    0 < -deriv (Bottom.cross p) (left C 64) ∧
    -deriv (Bottom.cross p) (left C 64) ≤ Bottom.factor p ∧
    |bend (Bottom.cross p) (left C 64)| ≤ (96*(2/Bottom.a^2)*Bottom.size p)/64 :=
  Bottom.cross_bound e.bottom (by rw [Bottom.enter e.joined.orbit]; exact e.input)

theorem bound : deriv (along z) u.X ≤ 64 := by
  have hs := e.joined.outlet.upper
  have hh : Real.sqrt u.s ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,hs.trans (by norm_num)⟩
  exact e.slope.2.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ) ≤ 16)) hh (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num))

theorem neg : deriv m u.X < 0 := by
  apply neg_of_mul_neg_left _ e.pos.le
  rw [e.leg.first]
  exact mul_neg_of_neg_of_pos (neg_pos.mp e.cross.1) e.slope.1

theorem small :
    1000000000000000 * (-deriv m u.X) ≤ Bottom.factor p * deriv (along z) u.X := by
  apply (mul_le_mul_of_nonneg_right e.speed (neg_nonneg.mpr e.neg.le)).trans
  rw [mul_comm,neg_mul,e.leg.first,← neg_mul]
  exact mul_le_mul_of_nonneg_right e.cross.2.1 e.slope.1.le

theorem tiny : 1000000000000 * (-deriv m u.X) ≤ Bottom.factor p := by
  have hf := e.cross.1.trans_le e.cross.2.1
  linarith only [e.small,mul_le_mul_of_nonneg_left e.bound hf.le,hf]

end Middle

namespace Series
variable {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts} (h : Series p C u)
include h

theorem finite : ∃ z m : ℕ → ℝ → ℝ, ∀ᶠ i in atTop,
    Middle (p i) (C i) (u i) (z i) (m i) := by
  obtain ⟨z,hz⟩ := select_tail (h.joined.mono fun _ hi => hi.leg)
  refine ⟨z,select_tail ?_⟩
  filter_upwards [h.joined,hz,Bottom.gate h.data.bad.toSequence,Bottom.entry h.data.bad.toSequence,
    h.data.speed.eventually_const_lt exp_lb,h.pulse_lim.1.eventually_lt_const
      (by norm_num : (1:ℝ)<2),h.small_A] with i hi hj hk hl hm hn ha
  have hx : 1000000000000000 < deriv (u i).lower (u i).b := hm
  obtain ⟨m,he⟩ := hi.finite hj hk hl ((by norm_num : (0:ℝ)<1000000000000000).trans hx)
  exact ⟨m,hi,hk,hl,hx.le,he,hj.bound hi hn.le ha⟩

end Series

end DH5.Infinity
end
