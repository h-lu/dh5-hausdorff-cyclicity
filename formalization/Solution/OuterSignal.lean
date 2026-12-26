module

public import Solution.WeightedJet

/-! ### Departure from a section of constant reciprocal radius -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Scalar

def signal (p : Params) (v : ℝ) := departure (F p) (fun _ => -v)

theorem signal_eq (p : Params) (v s : ℝ) (hv : v ≠ 0) :
    signal p v s = (P p s - m₁ p s*v) / (M p s - G p s/v) := by
  rw [signal,departure,deriv_const',zero_sub,← Rhs,rhs_eq,← mul_div_mul_left _
    (M p s - G p s/v) hv]
  rw [mul_sub v (M p s),mul_div_cancel₀ _ hv,mul_comm v (M p s)]

theorem signal_law (p : Params) (v : ℝ) (hv : v ≠ 0) : signal p v =
    fun s => (P p s - m₁ p s*v) / (M p s - G p s/v) :=
  funext fun s => signal_eq p v s hv

def speed0 (p : Params) (s v : ℝ) := M p s - G p s / v

theorem signal_deriv {p : Params} {v s : ℝ} (hv : v ≠ 0) (hs : s ≠ 0)
    (hd : speed0 p s v ≠ 0) :
    deriv (signal p v) s = ((1-2*p.δ*s+p.ε^2*v) -
      (2*p.ε^2*s^2 - s*gp p s/v)*(signal p v s/s)) / speed0 p s v := by
  have hu := hasDerivAt_id' s
  have h₁ : HasDerivAt (fun x => P p x - m₁ p x*v) (1-2*p.δ*s+p.ε^2*v) s := by
    convert! (hu.sub ((hu.pow 2).const_mul p.δ)).sub
      (((hu.const_mul (p.ε^2)).const_sub 1).mul_const v) using 1
    ring
  have h₂ : HasDerivAt (fun x => M p x - G p x/v) (2*p.ε^2*s-gp p s/v) s := by
    convert! ((((hu.pow 2).const_mul (p.ε^2)).const_add 1).sub ((Exterior.G_deriv p s).div_const v))
      using 1
    ring
  unfold speed0 at *
  rw [signal_law _ _ hv,(h₁.fun_div h₂ hd).deriv]
  dsimp only
  generalize M p s - G p s / v = d at *
  field_simp

namespace Outlet
variable {p : Params} {C : Orbit} {t w s : ℝ} (e : Outlet p C t w s)
include e

theorem outer_ratios :
    |G p s/V C s| ≤ 3*w^5 ∧ |s*gp p s/V C s| ≤ 4*w^5 := by
  have hs := e.s_pos
  have hw := e.pos
  have hh : s ∈ Icc t 64 := ⟨e.lt.le,e.upper.trans (by norm_num)⟩
  rw [abs_div,abs_div,abs_of_pos (pos_V e.orbit.2 _),e.hit,abs_mul,abs_of_pos hs,
    div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨(e.G_bound hh).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left (e.gp_bound hh) hs.le).trans_eq (by ring)⟩

theorem sign : 0 < signal p (V C s) s := by
  rw [signal,departure,deriv_const',zero_sub,← Rhs,rhs_eq]
  exact div_pos (mul_pos (pos_V e.orbit.2 _) (e.inside (right_mem_Icc.mpr e.lt.le)))
    (backward_pos e.orbit _)

end Outlet

end DH5.Infinity
end
