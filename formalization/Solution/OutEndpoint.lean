module

public import Solution.OutPass

/-! ### Strict loss for a bounded right abscissa -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane Scalar

structure End (p : Params) (c ω b K : ℝ) : Prop where
  large : 1 ≤ K
  room : m b ≤ 1-40*ω
  high : 1/2-2*ω ≤ m b*jump p c ω b
  bounded : jump p c ω b ≤ K
  bend : |error p c ω b| ≤ K

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}

theorem Port.end_bounds (e : Port l P r Ω M R) :
    ∃ K ≥ 1, ∀ᶠ i in l, let t := finish P r Ω M i
      m t ≤ 1-40*M⁻¹ ∧ 1/2-2*M⁻¹ ≤ m t*jump (P i) (r i) M⁻¹ t ∧
      jump (P i) (r i) M⁻¹ t ≤ K ∧
      |slope M⁻¹ (h (P i) (r i)) t| ≤ K ∧ |accel M⁻¹ (h (P i) (r i)) t| ≤ K := by
  have hh := e.jump_limit.div e.mlim (mp _).ne'
  let D := (1/(2-M⁻¹)-M⁻¹)/m (Real.log R)
  let L := |slope M⁻¹ 0 (Real.log R)|
  let W := |accel M⁻¹ 0 (Real.log R)|
  let K := max (max 1 (D+1)) (max (L+1) (W+1))
  have h₁ : m (Real.log R) < 1-40*M⁻¹ := by
    have hp := e.pos
    have hm := e.Mpos
    rw [m_eq,Real.exp_log hp]
    field_simp
    linarith only [e.high,hp]
  have h₂ : 1/2-2*M⁻¹ < 1/(2-M⁻¹)-M⁻¹ := by
    have hu := e.narrow
    unfold tiny at hu
    have ht := one_div_le_one_div_of_le (by linarith only [hu] : (0:ℝ)<2-M⁻¹)
      (sub_le_self _ e.α.le)
    linarith only [ht,e.α]
  refine ⟨K,le_max_of_le_left (le_max_left _ _),?_⟩
  filter_upwards [e.mlim.eventually_lt_const h₁,e.jump_limit.eventually_const_lt h₂,
    hh.eventually_lt_const (lt_add_one D),e.edge_limit.2.1.abs.eventually_lt_const (lt_add_one L),
    e.edge_limit.2.2.abs.eventually_lt_const (lt_add_one W)] with i hi hj hk hl hm
  simp only [Pi.div_apply,mul_div_cancel_left₀ _ (mp _).ne'] at hk
  exact ⟨hi.le,hj.le,hk.le.trans (le_max_of_le_left (le_max_right _ _)),
    hl.le.trans (le_max_of_le_right (le_max_left _ _)),hm.le.trans (le_max_of_le_right (le_max_right _ _))⟩

theorem Port.end_control (e : Port l P r Ω M R) (a : ℕ → ℝ)
    (he : ∀ᶠ i in l, Run (P i) (r i) (Ω i) M⁻¹ (a i) (finish P r Ω M i)) :
    ∃ K ≥ 1, ∀ᶠ i in l, End (P i) (r i) M⁻¹ (finish P r Ω M i) K := by
  obtain ⟨L,hL,hl⟩ := e.end_bounds
  let K := max L (3+(4000/M⁻¹+3*L+L)*4)
  have hk : 1 ≤ K := hL.trans (le_max_left _ _)
  refine ⟨K,hk,?_⟩
  filter_upwards [he,hl] with i hi hj
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hj
  refine ⟨hk,h₁,h₂,h₃.trans (le_max_left _ _),?_⟩
  let t := finish P r Ω M i
  let q := coeff (P i) (r i) 1
  let w := slant M⁻¹ (h (P i) (r i)) t
  have hb := hi.band _ (right_mem_Icc.mpr hi.span.le)
  rw [hi.endpt] at hb
  have hv : 1/4 ≤ jump (P i) (r i) M⁻¹ t := by
    have ht := e.narrow
    unfold tiny at ht
    have hs : 1/4 ≤ m t*jump (P i) (r i) M⁻¹ t :=
      (show 1/4 ≤ 1/2-2*M⁻¹ by linarith only [ht]).trans h₂
    apply le_of_mul_le_mul_left _ (mp t)
    exact (mul_le_of_le_one_left (by norm_num) (ml _)).trans hs
  have hg : |G q t w| ≤ 3 := abs_le.mpr ⟨hb.damping.1,hb.damping.2.trans
    (by linarith only [ml t])⟩
  rw [error,correction]
  apply le_trans _ (le_max_right _ _)
  apply (abs_sub _ _).trans
  apply add_le_add hg
  rw [abs_div,← jump,abs_of_pos ((by norm_num : (0:ℝ)<1/4).trans_le hv)]
  apply (div_le_div₀ (show 0 ≤ 4000/M⁻¹+3*L+L by have := e.α; have := zero_le_one.trans hL; positivity)
    _ (by norm_num) hv).trans (le_of_eq (by ring))
  apply (abs_sub _ _).trans
  apply add_le_add _ h₅
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (hb.radial (hi.thin _ (right_mem_Icc.mpr hi.span.le)))
    (mul_le_mul hg h₄ (abs_nonneg _) (by norm_num))

end DH5.Line.Outward
end
