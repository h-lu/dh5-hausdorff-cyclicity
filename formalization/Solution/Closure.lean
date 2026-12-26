module

public import Solution.Corrected

/-! ### Closure of the two projected intervals on one orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior

open Chart intervalIntegral
open Infinity (Cuts Joined jump)

variable {p : Params} {C : Orbit} {u : Cuts} (h : Joined p C u)
include h

theorem left : (∫ s in (-1:ℝ)..u.l, F p s) =
    (∫ s in (-1:ℝ)..u.t, P p s/G p s) - Left.T C u.t u.s +
      (Real.log (G p u.l) - Real.log (G p (-1)))/3 := by
  have ht : -1 < u.t := (by norm_num : (-1:ℝ)<0).trans h.center.pos
  have hv : u.t < u.l := h.t_lt
  have he := ht.trans hv
  have hn (x) (hx : x ∈ uIcc (-1:ℝ) u.l) : G p x ≠ 0 := by
    rw [uIcc_of_le he.le] at hx; exact (h.left _ hx.2).ne
  have hh : ContinuousOn (fun s => P p s/G p s) (uIcc (-1:ℝ) u.l) :=
    ContinuousOn.div (by unfold P; fun_prop) (by unfold G; fun_prop) hn
  have h₁ : uIcc (-1) u.t ⊆ uIcc (-1) u.l := uIcc_subset_uIcc_left
    (by rw [uIcc_of_le he.le]; exact ⟨ht.le,hv.le⟩)
  have h₂ : uIcc u.t u.l ⊆ uIcc (-1) u.l := uIcc_subset_uIcc_right
    (by rw [uIcc_of_le he.le]; exact ⟨ht.le,hv.le⟩)
  unfold F
  rw [correct_integral (by unfold P; fun_prop) (by unfold gp; fun_prop)
    (G_deriv p) (correct p) hn,← integral_add_adjacent_intervals
      (hh.mono h₁).intervalIntegrable (hh.mono h₂).intervalIntegrable,integral_symm u.l u.t,
      show (∫ s in u.l..u.t, P p s/G p s) = Left.T C u.t u.s from h.exit.integral]
  ring

theorem correction :
    Real.log (Bottom.g p 1)-Real.log (Bottom.g p (-u.r⁻¹)) +
      (Real.log (G p u.l)-Real.log (G p (-1))) =
      Real.log (-G p u.l)-Real.log (G p u.r)+3*Real.log u.r := by
  have hr := h.pos.trans h.order
  have he : Bottom.g p (-u.r⁻¹) = G p u.r / u.r^3 := by
    rw [Upper.g_eq _ (neg_ne_zero.mpr (inv_ne_zero hr.ne')),inv_neg,inv_inv,neg_neg]
    field_simp
  rw [he,Upper.g_eq p one_ne_zero,one_pow,inv_one,neg_one_mul,Real.log_neg_eq_log,Real.log_neg_eq_log,
    Real.log_div h.sharp.ne' (pow_ne_zero _ hr.ne'),Real.log_pow]
  push_cast; ring

theorem closure :
    J p u.l u.r = Real.log (Upper.W C u.b) - Real.log (V C u.s) +
      jump p C u.t + Real.log u.r + (Real.log (-G p u.l)-Real.log (G p u.r))/3 := by
  rw [J,right h,left h,Upper.T,Upper.time,Upper.one h.orbit,Left.T,jump]
  simp only [LogSlope.value]
  linarith only [correction h]

end DH5.Exterior
end
