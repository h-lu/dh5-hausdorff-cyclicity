module

public import Solution.CoreUniform

/-! ### Two variations and relative height in the regular central passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

def terms (s : Data) (t z : ℝ) :=
  |G s t z| + |G₂ s t z| + |Vz s t z * t/V s t z^2|

variable {s : Data} {z j m : ℝ → ℝ} {x y t : ℝ}
variable {K : ℝ}

theorem Arc.height (e : Arc s z x y) (ht : t ∈ Icc x y) : z t ≤ max (z x) (z y) := by
  rcases le_total 0 (k s z t) with h|h
  · apply le_max_of_le_right
    exact (le_add_of_nonneg_right (mul_nonneg h (sub_nonneg.mpr ht.2))).trans
      (e.convex _ ht _ (right_mem_Icc.mpr e.span.le))
  apply le_max_of_le_left
  exact (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos h
    (sub_nonpos.mpr ht.1))).trans (e.convex _ ht _ (left_mem_Icc.mpr e.span.le))

theorem terms_le (h : terms s t (z t) ≤ K) :
    |G s t (z t)| ≤ K ∧ |G₂ s t (z t)| ≤ K ∧ |w s z t*t/v s z t^2| ≤ K := by
  unfold terms at h
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans
    ((le_add_of_nonneg_right (abs_nonneg _)).trans h),
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans h),
    (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans h⟩

namespace Jet
variable (e : Jet s z x y j m) (hK : 0 < K) (hb : ∀ t ∈ Icc x y, terms s t (z t) ≤ K)
include e hb

theorem first (ht : t ∈ Icc x y) : |Real.log (j t)| ≤ (t-x)*K := by
  have h₁ := oscillation (f := fun r => Real.log (j r)) (K := K) ht.1 (fun r hr => by
    have hi : r ∈ Icc x y := ⟨hr.1,hr.2.trans ht.2⟩
    refine ⟨_,(e.dj r hi).log (e.pos r hi).ne',?_⟩
    rw [mul_div_cancel_right₀ _ (e.pos _ hi).ne']
    exact (terms_le (hb _ hi)).1)
  simpa only [e.start,Real.log_one,sub_zero] using h₁

include hK

theorem second : |m y| ≤ (y-x)*(K*Real.exp ((y-x)*K)) := by
  nth_rw 1 [← sub_zero (m y),← e.init]
  apply oscillation e.span.le
  intro r hr
  refine ⟨_,e.dm r hr,?_⟩
  rw [abs_mul,abs_of_pos (e.pos _ hr)]
  apply mul_le_mul (terms_le (hb _ hr)).2.1 _ (e.pos _ hr).le hK.le
  rw [← Real.log_le_iff_le_exp (e.pos _ hr)]
  exact ((le_abs_self _).trans (e.first hb hr)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 _) hK.le)

theorem relative (hw : ∀ t ∈ Icc x y, 0 ≤ w s z t) (hh : 0 ≤ s.H) :
    Real.log (j y)+Real.log (z x)-Real.log (z y) ≤ (y-x)*(K*max (z x) (z y)) := by
  have h₁ := upper (f := fun t => Real.log (j t)-Real.log (z t))
    (K := K*max (z x) (z y)) e.span.le (fun t ht => by
      have hj := e.pos _ ht
      have hz := e.positive _ ht
      have hv := e.speed _ ht
      refine ⟨_,((e.dj _ ht).log hj.ne').sub ((e.ode _ ht).log hz.ne'),?_⟩
      rw [mul_div_cancel_right₀ _ hj.ne']
      have he : G s t (z t)-F s t (z t)/z t =
          -(Vz s t (z t)*t/V s t (z t)^2)*z t -
            (s.H/(V s t (z t)*z t)+Vz s t (z t)*s.H/V s t (z t)^2) := by
        unfold G F N; field_simp; ring
      rw [he]
      apply (sub_le_self _ (add_nonneg (by positivity)
        (div_nonneg (mul_nonneg (hw t ht) hh) (sq_nonneg _)))).trans
      exact mul_le_mul ((neg_le_abs _).trans (terms_le (hb _ ht)).2.2) (e.height ht)
        hz.le hK.le)
  rw [e.start,Real.log_one] at h₁
  linarith only [h₁]

end Jet

end DH5.Line.Core
end
