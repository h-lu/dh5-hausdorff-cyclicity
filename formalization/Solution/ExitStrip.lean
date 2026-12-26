module

public import Solution.Room

/-! ### Uniqueness of the outward crossing and control on either side -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity.Outlet

open Chart LogSlope

variable {p : Params} {C : Orbit} {t w s u : ℝ} (h : Outlet p C t w s)
include h

theorem lt : t < s := by linarith only [h.lower,h.t_pos]
theorem s_pos : 0 < s := h.t_pos.trans h.lt

theorem data (hu : u ∈ Icc t 64) (hv : V C u ≤ w*u^2) :
    u/2 ≤ rise p u (V C u) ∧
    0 < LogSlope.width p C u ∧ LogSlope.width p C u < u*rise p u (V C u)/4 := by
  have hp := h.t_pos.trans_le hu.1
  obtain ⟨ha,hb⟩ := h.rise_bound hu (pos_V h.orbit.2 _) hv
  refine ⟨ha,gap_pos h.orbit _,?_⟩
  unfold LogSlope.width
  linarith only [hb,mul_le_mul_of_nonneg_right h.small (sq_nonneg u),
    mul_le_mul_of_nonneg_left ha hp.le,sq_pos_of_pos hp]

theorem derivative (hu : u ∈ Icc t 64) (he : V C u - w*u^2 = 0) :
    ∃ d, HasDerivAt (fun z => V C z - w*z^2) d u ∧ 0 < d := by
  have hv := pos_V h.orbit.2 u
  have he' := sub_eq_zero.mp he
  have hp := h.t_pos.trans_le hu.1
  obtain ⟨_,hd,hf⟩ := h.data hu he'.le
  have hr : 4*V C u < u*Rhs p u (V C u) := by
    rw [rhs_eq,← mul_div_assoc,lt_div_iff₀ (backward_pos h.orbit _)]
    unfold LogSlope.width LogSlope.gap rise at hf
    linarith only [mul_lt_mul_of_pos_left hf hv]
  refine ⟨_,(deriv_V h.orbit u).sub (((hasDerivAt_id' u).fun_pow 2).const_mul w),?_⟩
  norm_num
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hr,hv,he']

theorem before (hu : u ∈ Icc t s) : V C u ≤ w*u^2 := by
  rcases hu.2.eq_or_lt with rfl|ha
  · exact h.hit.le
  have hs : s ∈ Icc t 64 := ⟨h.lt.le,h.upper.trans (by norm_num)⟩
  obtain ⟨d,hd,hp⟩ := h.derivative hs (sub_eq_zero.mpr h.hit)
  obtain ⟨z,hz,h₀⟩ := ((before_pos hd hp).and (eventually_mem_set.mpr (Ioo_mem_nhdsLT ha))).exists
  rw [h.hit,sub_self] at hz
  have hc := (Chart.lower h.orbit).continuous
  refine (sub_neg.mp (barrier_from_right (f := fun x => V C x - w*x^2) h₀.1.le
    (by fun_prop) hz ?_)).le
  exact fun x hx => h.derivative ⟨hu.1.trans hx.1,hx.2.le.trans (h₀.2.le.trans hs.2)⟩

theorem after (hu : u ∈ Icc s 64) : w*u^2 ≤ V C u := by
  by_contra! hn
  have hc := (Chart.lower h.orbit).continuous
  have hh := barrier_from_right (f := fun x => V C x - w*x^2) hu.1 (by fun_prop)
    (sub_neg.mpr hn) (fun _ hx => h.derivative ⟨h.lt.le.trans hx.1,hx.2.le.trans hu.2⟩)
  rw [h.hit,sub_self] at hh
  exact (lt_irrefl _) hh

theorem inside (hu : u ∈ Icc t s) : 0 < rise p u (V C u) := by
  have hp := h.t_pos.trans_le hu.1
  exact (half_pos hp).trans_le (h.data ⟨hu.1,hu.2.trans
    (h.upper.trans (by norm_num))⟩ (h.before hu)).1

end DH5.Infinity.Outlet
end
