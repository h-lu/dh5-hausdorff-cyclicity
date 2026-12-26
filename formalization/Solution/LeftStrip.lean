module

public import Solution.Contact
public import Solution.ScalarBounds

/-! ### A parabolic barrier at the negative end of the horizontal passage -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Infinity
open Chart

def μ (p : Params) := max |p.a₁| (Real.sqrt |p.a₀|)

theorem nonneg (p : Params) : 0 ≤ μ p := le_max_of_le_left (abs_nonneg _)

theorem a₀ (p : Params) : |p.a₀| ≤ μ p^2 := by
  exact (Real.sq_sqrt (abs_nonneg p.a₀)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)

theorem a₁ (p : Params) : |p.a₁| ≤ μ p := le_max_left _ _

theorem mu_limit {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    Tendsto (fun i => μ (p i)) atTop (𝓝 0) := by
  simpa [μ] using! h.coeff.abs.max (h.intercept (Or.inl rfl)).abs.sqrt

theorem negative_limit {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0)
    {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t)) (ht : t ≤ 0) :
    Tendsto (fun i => V (C i) (s i)) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  obtain ⟨u,v,hg⟩ := select_profile h (Or.inl rfl) hl
  exact (hg.left_zero ht) ▸ hg.lim_V (hs.mono_left hl)

theorem right_limit {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0)
    {s : ℕ → ℝ} {t : ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun i => U (C i) (s i)) atTop (𝓝 (max (1-t) 0)) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  obtain ⟨u,v,hg⟩ := select_profile h (Or.inl rfl) hl
  rw [← hg.zero_right (hg.zero_barrier h hl t).1]
  exact hg.lim_U (hs.mono_left hl)

variable {p : Params} {C : Orbit} {t b η : ℝ}

theorem backward_pos (h : marked (normalField p) 0 C) (s : ℝ) :
    0 < M p s*V C s-G p s := by
  have hd := den_V h s
  unfold den at hd
  linarith only [hd]

theorem backward_eq (p : Params) (C : Orbit) (t : ℝ) :
    -Rhs p (-t) (V C (-t)) =
      V C (-t)*(m₁ p (-t)*V C (-t)-P p (-t))/(M p (-t)*V C (-t)-G p (-t)) := by
  rw [rhs_eq]
  ring

theorem backward_deriv (h : marked (normalField p) 0 C) (t : ℝ) :
    HasDerivAt (fun r => V C (-r)) (-Rhs p (-t) (V C (-t))) t := by
  convert! (deriv_V h (-t)).comp t (hasDerivAt_id' t).neg using 1
  ring

theorem slow (h : marked (normalField p) 0 C) (ht : 0 ≤ t) (hd : 0 ≤ p.δ) :
    t*V C (-t) < -Rhs p (-t) (V C (-t)) * (M p (-t)*V C (-t)-G p (-t)) := by
  have hv := pos_V h.2 (-t)
  have hm : 0 < m₁ p (-t) := by rw [m₁,mul_neg,sub_neg_eq_add]; positivity
  have hp : t ≤ -P p (-t) := by unfold P; linarith only [mul_nonneg hd (sq_nonneg (-t))]
  rw [backward_eq,div_mul_cancel₀ _ (backward_pos h _).ne',mul_comm t]
  apply mul_lt_mul_of_pos_left _ hv
  linarith only [hp,mul_pos hm hv]

theorem strip (h : marked (normalField p) 0 C) (hd : 0 ≤ p.δ) (ht : 0 ≤ t) (hb : t ≤ b)
    (hη : η ≤ 1/8) (hv : V C (-b) < η*b^2)
    (hg : ∀ s ∈ Icc t b, M p (-s) ≤ 2 ∧ -G p (-s) ≤ η*s^2) :
    V C (-t) < η*t^2 := by
  apply sub_neg.mp
  apply upper_at_left (f := fun s => V C (-s)-η*s^2) hb
    (by have := (lower h).continuous; fun_prop) (sub_neg.mpr hv)
  intro s hs h₀
  obtain ⟨hm,hg'⟩ := hg s ⟨hs.1,hs.2.le⟩
  have h₁ := le_of_sub_nonneg h₀
  have hs₀ := ht.trans hs.1
  have h₂ := pos_V h.2 (-s)
  have h₃ : M p (-s)*V C (-s)-G p (-s) ≤ 3*V C (-s) := by
    linarith only [h₁,hg',mul_le_mul_of_nonneg_right hm h₂.le]
  have h₄ := slow h hs₀ hd
  have h₅ := backward_pos h (-s)
  refine ⟨_,(backward_deriv h s).sub (((hasDerivAt_id' s).fun_pow 2).const_mul η),?_⟩
  dsimp
  norm_num
  apply lt_of_mul_lt_mul_right _ h₅.le
  have h₆ : η*(2*s) ≤ s/4 := by linarith only [mul_le_mul_of_nonneg_right hη hs₀]
  linarith only [h₄,mul_le_mul_of_nonneg_right h₆ h₅.le,
    mul_le_mul_of_nonneg_left h₃ hs₀,mul_nonneg hs₀ h₂.le]

end DH5.Infinity
end
