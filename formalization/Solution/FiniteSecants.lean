module

public import Solution.StiffBounds

/-! ### Exact secants across the two regular pieces and the lower transfer -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart Scalar Infinity

def kL (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) :=
  amplitude (stiff p c (left C)) u.s 64
def kR (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) :=
  amplitude (stiff p c (U C)) (α u) (-64)
def fL (p : Params) (C : Orbit) (u : Cuts) :=
  amplitude (A₁ p C) u.s 64
def fR (p : Params) (C : Orbit) (u : Cuts) :=
  amplitude (fun x => Fu p x (U C x)) (α u) (-64)
def β (C : Orbit) := Bottom.W C (-Bottom.a)
def ρ (p : Params) (c : ℝ) (C : Orbit) :=
  (Bottom.T p (β C)-Bottom.T p (low p c (-Bottom.a)))/(β C-low p c (-Bottom.a))
def rate (p : Params) (C : Orbit) := deriv (Bottom.T p) (β C)

theorem int_nonpos {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (hf : ∀ x ∈ Icc a b, f x ≤ 0) :
    (∫ x in a..b, f x) ≤ 0 := by
  have hh := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume)
    (f := fun x => -f x) h (fun _ ht => neg_nonneg.mpr (hf _ ht))
  rwa [intervalIntegral.integral_neg,neg_nonneg] at hh

namespace Exact
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ} {x : ℝ}
    (h : Exact p c C u z m)
include h

theorem left_offset (hx : x ∈ Icc u.s 64) :
    |offset p c (left C) x| ≤ J p c * delta p c C u := by
  have he := h.response (graph_left h.joins.orbit) u.s x
  have hp : Scalar.amplitude (stiff p c (left C)) u.s x ≤ 1 :=
    Real.exp_le_one_iff.mpr (int_nonpos hx.1
      (fun t ht => (h.left_stiff ⟨ht.1,ht.2.trans hx.2⟩).1))
  rw [abs_of_neg (below h.root h.joins.orbit _),he,← h.delta_eq,← mul_neg]
  exact mul_le_of_le_one_left (neg_pos.mpr (below h.root h.joins.orbit _)).le hp

theorem left_diff : 64*(β C-low p c (-Bottom.a)) =
    kL p c C u * (J p c * delta p c C u) := by
  rw [← h.delta_eq,mul_neg,kL,← h.response (graph_left h.joins.orbit),
    β,Bottom.V_eq h.joins.orbit (neg_neg_of_pos Bottom.a_pos)]
  norm_num [Bottom.a,offset,left,base,low]; ring

theorem right_diff : 64*(Bottom.T p (β C)-Bottom.T p (low p c (-Bottom.a))) =
    offset p c (U C) (-64) := by
  rw [h.low_eq,β,Bottom.marked_T h.joins.orbit,Bottom.U_eq h.joins.orbit Bottom.a_pos]
  norm_num [Bottom.a,offset,base,low]; ring

theorem β_pos : 0 < β C-low p c (-Bottom.a) := by
  apply pos_of_mul_pos_right (a := 64) _ (by norm_num)
  rw [h.left_diff]
  exact mul_pos (Real.exp_pos _) (mul_pos h.ref.hj h.delta_pos)

theorem rate_pos : 0 < rate p C := (Bottom.uniform h.cmp.bottom h.cmp.input).2.1

theorem ρ_pos : 0 < ρ p c C := div_pos
  (pos_of_mul_pos_right (a := 64) (by rw [h.right_diff]; exact above h.root h.joins.orbit _) (by norm_num))
  h.β_pos

theorem ρ_bound : ρ p c C ≤ Bottom.factor p := by
  have hh := Bottom.difference h.cmp.bottom h.ref.input h.cmp.input
  rw [ρ,div_le_iff₀ h.β_pos]
  rw [abs_of_pos (show 0 < Bottom.W C (-Bottom.a)-low p c (-Bottom.a) from h.β_pos)] at hh
  exact (le_abs_self _).trans hh

theorem ratio : offset p c (U C) (-64) = ρ p c C * (kL p c C u * (J p c*delta p c C u)) := by
  have hn := h.β_pos
  rw [← h.left_diff,← h.right_diff,ρ]; field_simp

theorem secant :
    kR p c C u * (c*α u*d p c C u) = ρ p c C*kL p c C u*delta p c C u := by
  have he := h.ratio
  rw [h.response (graph_U h.joins.orbit) (α u) (-64),h.ref.endpoint] at he
  apply mul_left_cancel₀ h.ref.hj.ne'
  unfold kR
  linear_combination he

theorem kL_le : kL p c C u ≤ 1 := Real.exp_le_one_iff.mpr
  (int_nonpos (h.joins.outlet.upper.trans (by norm_num))
    (fun _ hx => (h.left_stiff hx).1))

theorem kR_le : 1 ≤ kR p c C u := by
  apply Real.one_le_exp_iff.mpr
  rw [intervalIntegral.integral_symm]
  exact neg_nonneg.mpr (int_nonpos
    (by linarith only [h.ref.range.1]) (fun _ ht => (h.ref.contract ht).trans (by norm_num)))

theorem right_offset (hx : x ∈ Icc (-64) (α u)) :
    offset p c (U C) x ≤ J p c * delta p c C u := by
  have ha : amplitude (stiff p c (U C)) (-64) x ≤ 1 :=
    Real.exp_le_one_iff.mpr (int_nonpos hx.1
      (fun _ ht => (h.ref.contract ⟨ht.1,ht.2.trans hx.2⟩).trans (by norm_num)))
  rw [h.response (graph_U h.joins.orbit) (-64) x]
  apply (mul_le_of_le_one_left (above h.root h.joins.orbit _).le ha).trans
  rw [h.ratio]
  have hf := h.ρ_bound.trans (h.joins.floor.trans (h.joins.outlet.small.trans
    (by norm_num : (1:ℝ)/1024 ≤ 1)))
  have hp := mul_pos h.ref.hj h.delta_pos
  exact (mul_le_of_le_one_left (mul_pos (Real.exp_pos _) hp).le hf).trans
    (mul_le_of_le_one_left hp.le h.kL_le)

end Exact

end DH5.Guide
end
