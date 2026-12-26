module

public import Solution.CoreDifferential

/-! ### Estimating increments from the variational equations -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

variable {f : ℝ → ℝ} {x y K : ℝ}

theorem slope_point (hxy : x < y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t) :
    ∃ t ∈ Ioo x y, HasDerivAt f ((f y-f x)/(y-x)) t := by
  have hc : ContinuousOn f (Icc x y) := fun t ht =>
    (h t ht).choose_spec.continuousAt.continuousWithinAt
  obtain ⟨t,ht,hd⟩ := exists_deriv_eq_slope f hxy hc (fun t ht =>
    (h t (Ioo_subset_Icc_self ht)).choose_spec.differentiableAt.differentiableWithinAt)
  exact ⟨t,ht,hd ▸ (h t (Ioo_subset_Icc_self ht)).choose_spec.differentiableAt.hasDerivAt⟩

theorem upper (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t ∧ d ≤ K) :
    f y-f x ≤ (y-x)*K := by
  rcases hxy.eq_or_lt with h'|h'
  · simp [h']
  obtain ⟨t,ht,hd⟩ := slope_point h' (fun t ht => (h t ht).imp fun _ hd => hd.1)
  obtain ⟨d,he,hk⟩ := h t (Ioo_subset_Icc_self ht)
  rw [he.unique hd,div_le_iff₀ (sub_pos.mpr h')] at hk
  rwa [mul_comm]

theorem climb (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t ∧ K ≤ d) :
    (y-x)*K ≤ f y-f x := by
  have hh := upper (f := -f) (K := -K) hxy (fun t ht => by
    obtain ⟨d,hd,h₁⟩ := h t ht
    exact ⟨_,hd.neg,neg_le_neg h₁⟩)
  simp only [Pi.neg_apply] at hh
  linarith only [hh]

theorem oscillation (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t ∧ |d| ≤ K) :
    |f y-f x| ≤ (y-x)*K := by
  rw [abs_le]
  constructor
  · rw [← mul_neg]
    exact climb hxy (fun t ht => (h t ht).imp fun _ hd => ⟨hd.1,(abs_le.mp hd.2).1⟩)
  exact upper hxy (fun t ht => (h t ht).imp fun _ hd => ⟨hd.1,(abs_le.mp hd.2).2⟩)

theorem inc (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : f x ≤ f y := by
  simpa using climb hxy h

theorem dec (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt f d t ∧ d ≤ 0) : f y ≤ f x := by
  simpa using upper hxy h

theorem upper_exp {u : ℝ → ℝ} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt u d t ∧ d ≤ K*u t) :
    u y ≤ u x*Real.exp ((y-x)*K) := by
  have he : u y*Real.exp (-(y*K)) ≤ u x*Real.exp (-(x*K)) := by
    apply dec (f := fun t => u t*Real.exp (-(t*K))) hxy
    intro t ht
    obtain ⟨d,hd,hh⟩ := h _ ht
    refine ⟨_,hd.mul ((hasDerivAt_id' t).mul_const K).neg.exp,?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(t*K))).le]
  rwa [← mul_le_mul_iff_left₀ (Real.exp_pos (-(y*K))),mul_assoc,← Real.exp_add,
    show (y-x)*K+ -(y*K) = -(x*K) by ring]

theorem lower_exp {u : ℝ → ℝ} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d, HasDerivAt u d t ∧ K*u t ≤ d) :
    u x*Real.exp ((y-x)*K) ≤ u y := by
  have he := upper_exp (u := -u) (K := K) hxy (fun t ht => by
    obtain ⟨d,hd,hh⟩ := h _ ht
    exact ⟨_,hd.neg,by simp only [Pi.neg_apply,mul_neg,neg_le_neg_iff,hh]⟩)
  simpa using he

end DH5.Line.Core
end
