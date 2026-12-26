module

public import Solution.OuterLimits

/-! ### The first finite transition in logarithmic slope -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Scalar

def OutLeg (p : Params) (C : Orbit) (u : Cuts) (z : ℝ → ℝ) :=
  Exit (normalField p) point u.s 64 (left C) (A₁ p C) (A₂ p C) (F p)
    (fun _ => -V C u.s) z

variable {p : Params} {C : Orbit} {u : Cuts} {z : ℝ → ℝ}

theorem Joined.leg (e : Joined p C u) : ∃ z, OutLeg p C u z := by
  have hs : u.s < 64 := e.outlet.upper.trans_lt (by norm_num)
  obtain ⟨z,hz⟩ := (graph_left e.orbit).leave hs.ne
    (j := fun _ => -V C u.s) contDiffAt_const rfl e.outlet.sign.ne'
  exact ⟨z,(hz.resolve_right (fun hh => hs.not_gt hh.1)).2⟩

theorem Joined.exp_X (e : Joined p C u) : Real.exp u.X = u.s := Real.exp_log e.outlet.s_pos

theorem exp_bend (x : ℝ) : bend Real.exp x = 1 := by
  rw [bend,dd,Real.deriv_exp,Real.deriv_exp,div_self (Real.exp_pos _).ne']

def along (z : ℝ → ℝ) := z ∘ Real.exp

namespace OutLeg
variable (h : OutLeg p C u z) (e : Joined p C u)
include h e

theorem route : Route (normalField p) (Left.start (V C u.s)) (point 64) u.X (along z) := by
  unfold OutLeg at h
  have hc : C2 Real.exp u.X := Real.contDiff_exp.contDiffAt
  have hd : C2 z (Real.exp u.X) := e.exp_X.symm ▸ h.route.1
  exact h.route.reparam hc e.exp_X (hd.comp u.X hc)
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

theorem arrives : along z u.X = left C 64 := by
  unfold OutLeg at h
  rw [along,comp_apply,e.exp_X,h.endpoint]

theorem jets :
    deriv (along z) u.X = pulse p C u u.s * amplitude (A₁ p C) u.s 64 * u.s ∧
    bend (along z) u.X = (deriv (pulse p C u) u.s / pulse p C u u.s - A₁ p C u.s +
      pulse p C u u.s * D₂ p C u) * u.s + 1 := by
  unfold OutLeg at h
  have hc : C2 Real.exp u.X := Real.contDiff_exp.contDiffAt
  have hd : C2 z (Real.exp u.X) := e.exp_X.symm ▸ h.route.1
  have hn : deriv z (Real.exp u.X) ≠ 0 := by
    rw [e.exp_X,h.first]
    exact (mul_pos e.outlet.sign (Real.exp_pos _)).ne'
  have he : deriv Real.exp u.X ≠ 0 := by rw [Real.deriv_exp]; exact (Real.exp_pos _).ne'
  rw [along,d_comp hd hc,bend_comp hd hc hn he,exp_bend,Real.deriv_exp,e.exp_X,h.first,h.second]
  exact ⟨rfl,rfl⟩

theorem bound (hp : pulse p C u u.s / u.s ≤ 2)
    (ha : ∀ x ∈ Icc u.s 64, x*A₁ p C x ≤ 1/2) :
    0 < deriv (along z) u.X ∧ deriv (along z) u.X ≤ 16*u.s*Real.sqrt u.s := by
  rw [(h.jets e).1]
  have hs := e.outlet.s_pos
  have hh : 0 < amplitude (A₁ p C) u.s 64 := Real.exp_pos _
  have hi := sqrt_amplitude hs (e.outlet.upper.trans (by norm_num)) (graph_left e.orbit).cont_Fu ha
  have hu : amplitude (A₁ p C) u.s 64 * u.s ≤ 8*Real.sqrt u.s := by
    rw [le_div_iff₀ hs] at hi
    change amplitude (A₁ p C) u.s 64 ^ 2 * u.s ≤ 64 at hi
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le]
    linarith only [mul_le_mul_of_nonneg_right hi hs.le]
  rw [div_le_iff₀ hs] at hp
  refine ⟨mul_pos (mul_pos e.outlet.sign hh) hs,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul hp hu (by positivity) (by positivity)).trans_eq (by ring)

end OutLeg

end DH5.Infinity
end
