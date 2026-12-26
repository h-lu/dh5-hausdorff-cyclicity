module

public import Solution.RegularNeed

/-! ### Derivation of the necessary inequality on every remaining sequence -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

namespace Complete
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}
    {y Y : ℕ → ℝ → ℝ} {D E : ℕ → ℝ}
variable (e : Complete l p c Γ z k K M B j x d t f g u y Y D E)
include e

theorem inequality : ∀ᶠ i in l, Need (A (p i) (c i)) (D i) (E i) (vel u x i)
    |curv u x i| (tol p c x M i) := by
  obtain ⟨C,hC,hb⟩ := e.bridge
  filter_upwards [e.neg,e.pos,e.gap.eventually (eventually_ge_atTop 0),e.jets,e.comparison,
    e.wrong,e.tolerance,e.dust hC,hb,e.L.slide,e.R.slide,e.core (-K),e.core K]
    with i hn hp hg hu hc hw hz ht he ha hr hx hy
  let m := scale p c i
  let s := left p c Γ M i
  let a := A (p i) (c i)
  let L := vel u x i
  let Z := tol p c x M i
  have hZ : 0 < Z := hz.1
  have hZ' : Z ≤ 1/2 := hz.2.1.trans (e.small.trans (by norm_num [cap]))
  have hq : budget (cfg p c (-1) i) M⁻¹ s ≤ Z := budget_order (sub_nonneg.mp hg) e.wp.le
  have hd := hn.dpos
  have hE := hp.dpos
  have hl := hu.1
  have hl' := hu.2.1
  have h₀ := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 100000000)
  rcases le_or_gt 0 (h (p i) (c i)) with hH|hH
  · apply need hd hE hl hl' hZ.le ((budget_bounds hn).1.trans h₀) (budget_bounds hp).1
    apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg (abs_nonneg _) hd.le) hE.le)
    apply log_compare hd hE hl hl' ⟨hZ.le,hZ'⟩ hn.amplitude_pos hp.amplitude_pos (amp_range hn).2
    have h₁ := (sign_height ha (by simpa using hx)).1 (by simpa [coeff] using hH)
    have h₂ := (sign_height hr (by simpa using hy)).2 (by simpa [coeff] using hH)
    rw [neg_one_mul] at h₁
    rw [one_mul] at h₂
    have hz' : gainLog p c Γ K i+Real.log (raw m (d i))-Real.log (raw m (t i)) ≤ Z := by
      have hl₁ := Real.log_le_log hn.raw_pos h₁
      have hl₂ := Real.log_le_log hy.pos h₂
      unfold gainLog Core.derivative
      unfold Core.curve at ht
      unfold m scale
      linarith only [hl₁,hl₂,he.match_h hH,ht.1]
    have h₃ := hc.1
    unfold lg logD at h₃
    rw [amplitude,amplitude,Real.log_div (mul_pos hd (neg_pos.mpr hn.slope)).ne' hn.raw_pos.ne',
      Real.log_div (mul_pos hE (neg_pos.mpr hp.slope)).ne' hp.raw_pos.ne',
      Real.log_mul hd.ne' (neg_pos.mpr hn.slope).ne',
      Real.log_mul hE.ne' (neg_pos.mpr hp.slope).ne']
    unfold m at hz'
    linarith only [hz',h₃]
  have hN : multiplier p Γ i = 1 := by
    by_contra hh
    exact hw ⟨hH,fun he => (hh he).elim⟩
  have hbad := le_of_not_gt fun h => hw ⟨hH,fun _ => (hc.2 hN).2 h⟩
  apply need hd hE hl hl' hZ.le ((budget_bounds hn).2.trans h₀) (budget_bounds hp).2
  apply bend_compare hd hE hl hl' hZ.le hbad
  · exact (mul_le_mul_of_nonneg_right he.second (abs_nonneg _)).trans ht.2
  exact hn.small.trans (pow_le_one₀ e.wp.le (e.small.trans (by norm_num [cap])))

end Complete

end DH5.Line.Regular
end
