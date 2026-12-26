module

public import Solution.FiniteSecants

/-! ### Distortion of the lower transfer relative to the invariant secant -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart Infinity

theorem log_mvt {f : ℝ → ℝ} {a b K : ℝ} (hab : a < b)
    (hh : ∀ x ∈ Icc a b, C2 f x ∧ 0 < deriv f x ∧ |bend f x| ≤ K) :
    |Real.log (deriv f b / ((f b-f a)/(b-a)))| ≤ K*(b-a) := by
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope f hab
    (fun t ht => (hh _ ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hh _ (Ioo_subset_Icc_self ht)).1.d.differentiableAt.differentiableWithinAt)
  have ht := Ioo_subset_Icc_self hx
  have hg (y) (hy : y ∈ Icc a b) :
      HasDerivAt (fun t => Real.log (deriv f t)) (bend f y) y :=
    (hh _ hy).1.dd.log (hh _ hy).2.1.ne'
  have hy := right_mem_Icc.mpr hab.le
  have hk : 0 ≤ K := (abs_nonneg _).trans (hh _ ht).2.2
  rw [← he,Real.log_div (hh _ hy).2.1.ne' (hh _ ht).2.1.ne']
  have hl : |Real.log (deriv f b)-Real.log (deriv f x)| ≤ K * |b-x| := by
    simp only [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := bend f)
      (fun _ hz => (hg _ hz).hasDerivWithinAt)
      (fun _ hz => by rw [Real.norm_eq_abs]; exact (hh _ hz).2.2) (convex_Icc _ _) ht hy
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (by linarith only [ht.1]) hk)

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ} (h : Exact p c C u z m)
include h

theorem distortion :
    |Real.log (rate p C/ρ p c C)| ≤
      (96*(2/Bottom.a^2)*Bottom.size p)*delta p c C u := by
  have hh : Icc (low p c (-Bottom.a)) (β C) ⊆ Bottom.inputs :=
    Icc_subset_Ioo h.ref.input.1 h.cmp.input.2
  apply (log_mvt (sub_pos.mp h.β_pos) (f := Bottom.T p) (K := 96*(2/Bottom.a^2)*Bottom.size p)
    (fun x hx => ?_)).trans
  · have hb : 0 ≤ 96*(2/Bottom.a^2)*Bottom.size p := by
      have := Bottom.size_nonneg p; unfold Bottom.a; positivity
    apply mul_le_mul_of_nonneg_left _ hb
    have hp := mul_pos h.ref.hj h.delta_pos
    have hl : kL p c C u * (J p c*delta p c C u) ≤ J p c * delta p c C u :=
      mul_le_of_le_one_left hp.le h.kL_le
    linarith only [hl,h.left_diff,mul_le_mul_of_nonneg_right h.ref.j_range.2 h.delta_pos.le,h.delta_pos]
  obtain ⟨hc,hd,_,he⟩ := Bottom.uniform h.cmp.bottom (hh hx)
  rw [two_eq] at he
  exact ⟨hc.of_le (by norm_num),hd,(abs_of_nonneg he.1).le.trans he.2⟩

theorem right_shift :
    d p c C u ≤ 4*Bottom.factor p*delta p c C u := by
  have ha := h.ref.range.1
  have he := mul_le_mul h.ref.c_range.1 ha (by norm_num) h.ref.pos.le
  have hp := mul_pos (mul_pos h.ref.pos ((by norm_num : (0:ℝ)<1/2).trans_le ha)) h.ref.d_pos
  have hk : ρ p c C * kL p c C u ≤ Bottom.factor p :=
    (mul_le_of_le_one_right h.ρ_pos.le h.kL_le).trans h.ρ_bound
  linarith only [h.secant,mul_le_mul_of_nonneg_right he h.ref.d_pos.le,
    le_mul_of_one_le_left hp.le h.kR_le,mul_le_mul_of_nonneg_right hk h.delta_pos.le]

end Exact

end DH5.Guide
end
