module

public import Solution.FlightMap

/-! ### Asymptotic jets of the incoming transition -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Upper

open Track

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {d : ℕ → Shot}

theorem cubic_limit (h : Sequence p C 0) {s : ℕ → ℝ} {x : ℝ} (hs : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun i => G (p i) (s i)) atTop (𝓝 0) := by
  obtain ⟨h₀,h₂,hδ⟩ := h.limit (Or.inl rfl)
  simpa [G] using! ((h₀.add (h.coeff.mul hs)).add (h₂.mul (hs.pow 2))).add (hδ.mul (hs.pow 3))

theorem denominator (h : Sequence p C 0) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun i => denom (p i) (s i)) atTop (𝓝 1) := by
  have hh := hs.sub ((h.limit (Or.inl rfl)).2.2.mul (hs.pow 2))
  simpa [denom,P] using! ((hs.pow 2).mul hh).add (hs.mul (cubic_limit h hs))

theorem flight_limits (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Passage (p i) (C i) (b i) (d i)) :
    Tendsto (fun i => step (flight (C i) (b i) (d i)) (b i)/G (p i) (r (d i))) atTop (𝓝 1) ∧
    Tendsto (fun i => (changeRate (flight (C i) (b i) (d i)) (b i)-deriv (B (p i)) (d i).pos)/
      G (p i) (r (d i))) atTop (𝓝 0) := by
  have he := err_limit h hb
  have ht := denominator h (slope_limit h hb hd)
  have hs := (pos_limit h hb hd).eventually_ne (by norm_num : (-1:ℝ) ≠ 0)
  have hl : Tendsto (fun i => step (flight (C i) (b i) (d i)) (b i)/B (p i) (d i).pos)
      atTop (𝓝 1) := by
    apply tendsto_sum_zero (tendsto_const_nhds (x := (1:ℝ)))
    exact abs_bound_zero (by simpa using! he.const_mul (1048576:ℝ) :
      Tendsto (fun i => 1048576*error (C i) (b i)) atTop (𝓝 0)) (hd.mono fun _ hi => hi.errors.1)
  have hj : Tendsto (fun i => (changeRate (flight (C i) (b i) (d i)) (b i)-
      deriv (B (p i)) (d i).pos)/B (p i) (d i).pos) atTop (𝓝 0) :=
    abs_bound_zero (by simpa using! he.const_mul (17825792:ℝ) :
      Tendsto (fun i => 17825792*error (C i) (b i)) atTop (𝓝 0)) (hd.mono fun _ hi => hi.errors.2)
  have heq (i) (hs : (d i).pos ≠ 0) (hu : denom (p i) (r (d i)) ≠ 0) (v : ℝ) :
      v/B (p i) (d i).pos/denom (p i) (r (d i)) = v/G (p i) (r (d i)) := by
    unfold r at hu ⊢
    rw [B_eq _ hs,div_div_eq_mul_div,div_right_comm,mul_div_cancel_right₀ _ hu]
  have hh := hs.and (ht.eventually_ne one_ne_zero)
  have ha := hl.div ht one_ne_zero
  have hc := hj.div ht one_ne_zero
  rw [div_one] at ha hc
  exact ⟨ha.congr' (hh.mono fun i hi => heq i hi.1 hi.2 _),
    hc.congr' (hh.mono fun i hi => heq i hi.1 hi.2 _)⟩

theorem sections (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1))) :
    ∀ᶠ i in atTop, Section (normalField (p i)) (C i) (start (W (C i) (b i))) (b i) := by
  filter_upwards [f_bound h,hb.eventually_const_lt (by norm_num : (-2:ℝ) < -1),
    hb.eventually_lt_const (by norm_num : (-1:ℝ) < 1)] with i hi hj hk
  have hf := (hi _ ⟨hj.le,hk.le⟩).1
  have hm := mul_nonneg (sub_nonneg.mpr hk.le) (pos (h.orbit i).2 (b i)).le
  apply section_right (h.orbit i)
  unfold f at *
  linarith only [hf,hm]

end DH5.Upper
end
