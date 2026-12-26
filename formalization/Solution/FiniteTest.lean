module

public import Solution.FiniteBend

/-! ### Comparison of first and second derivatives at the left cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart

variable {p : Params} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}

def Cuts.speed (u : Cuts) (C : Orbit) := step (u.leave C) u.X
def Cuts.arrival (u : Cuts) (p : Params) (C : Orbit) := step (u.enter p C) u.b
def Cuts.diff (u : Cuts) (p : Params) (C : Orbit) :=
  changeRate (u.enter p C) u.b - changeRate (u.leave C) u.X

namespace Joined
variable (e : Joined p C u)
include e

theorem P_lower : 3/4*u.l ≤ P p u.l ∧ P p u.l ≤ u.l :=
  (e.linear (left_mem_Icc.mpr e.order.le)).2.2

theorem P_pos : 0 < P p u.l := (mul_pos (by norm_num) e.pos).trans_le e.P_lower.1

omit e in
theorem left_speed : Left.B p u.out.pos = G p u.l/(u.l*P p u.l) := rfl

theorem negative : Left.B p u.out.pos < 0 := by
  rw [left_speed]
  exact div_neg_of_neg_of_pos (e.left _ le_rfl) (mul_pos e.pos e.P_pos)

theorem speed_bounds : u.speed C < 0 ∧ -(u.speed C)*u.l^2 ≤ 2*(-G p u.l) := by
  have hh := abs_le.mp e.exit.rate.1
  have ht : u.speed C / Left.B p u.out.pos ∈ Icc (1/2) (3/2) := by
    unfold Cuts.speed Cuts.X Cuts.leave
    constructor <;> linarith only [hh.1,hh.2,e.exit.small]
  have h₁ := (le_div_iff_of_neg e.negative).mp ht.1
  have h₂ := (div_le_iff_of_neg e.negative).mp ht.2
  refine ⟨by linarith only [h₁,e.negative],?_⟩
  have hs : u.speed C < 0 := by linarith only [h₁,e.negative]
  rw [left_speed,← mul_div_assoc,div_le_iff₀ (mul_pos e.pos e.P_pos)] at h₂
  linarith only [h₂,mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left e.P_lower.1 e.pos.le) hs.le]

end Joined

namespace Middle
variable (e : Middle p C u z m)
include e

theorem compare :
    Compare (normalField p) (u.start C) (LogSlope.point u.t) u.X (u.enter p C ∘ m) (u.leave C) := by
  have hh : Route (normalField p) (Upper.start (Upper.W C u.b)) (LogSlope.point u.t)
      (m u.X) (u.enter p C) := by rw [e.leg.arrives]; exact e.joined.arc.1
  exact ⟨hh.comp e.leg.route,e.joined.exit.route,
    by rw [comp_apply,e.leg.arrives,e.joined.arc.2]; exact e.joined.exit.end_eq.symm,
    step_ne e.joined.speed_bounds.1.ne⟩

theorem test (ha : 0 < u.arrival p C) (hf : 1 ≤ floquetMultiplier (normalField p) C) :
    u.arrival p C ≤ deriv m u.X * u.speed C := by
  have hh := (e.compare.normal rfl e.joined.section.1 e.joined.orbit).1 hf
  have hs := e.leg.route.1
  have he : C2 (u.enter p C) (m u.X) := e.leg.arrives.symm ▸ e.joined.arc.1.1
  rw [d_comp he hs,e.leg.arrives,div_eq_mul_inv,mul_assoc] at hh
  have hd := inv_pos.mp (show 0 < (deriv (u.enter p C) u.b)⁻¹ from ha)
  rw [Cuts.arrival,step,inv_le_iff_one_le_mul₀ hd,mul_comm]
  exact hh

theorem neutral (ha : 0 < u.arrival p C) (hf : floquetMultiplier (normalField p) C = 1)
    (hb : u.speed C * bend m u.X < u.diff p C) : positiveBend (normalField p) C := by
  obtain ⟨hd,hh⟩ := (e.compare.normal rfl e.joined.section.1 e.joined.orbit).2 hf
  apply hh
  apply mul_pos e.joined.section.2
  have hs := e.leg.route.1
  have he : C2 (u.enter p C) (m u.X) := e.leg.arrives.symm ▸ e.joined.arc.1.1
  have hn : deriv (u.enter p C) (m u.X) ≠ 0 := by
    rw [e.leg.arrives]; exact step_ne ha.ne'
  have hk : u.arrival p C = deriv m u.X * u.speed C := by
    rw [d_comp he hs,e.leg.arrives] at hd
    unfold Cuts.arrival Cuts.speed step
    rw [← hd,mul_inv_rev,mul_inv_cancel_left₀ e.neg.ne]
  rw [bend_comp he hs hn e.neg.ne,e.leg.arrives]
  rw [Cuts.diff,changeRate_eq,changeRate_eq] at hb
  change u.speed C * _ < -_ * u.arrival p C - -_ * u.speed C at hb
  rw [hk] at hb
  apply pos_of_mul_neg_left _ e.joined.speed_bounds.1.le
  linarith only [hb]

end Middle

end DH5.Infinity
end
