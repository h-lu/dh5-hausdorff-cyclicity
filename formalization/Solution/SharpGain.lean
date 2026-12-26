module

public import Solution.Gain

/-! ### Superpolynomial smallness absorbs the cost of entering the upper chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Track LogSlope

variable {p : Params} {C : Orbit} {K r : ℝ} {N : ℕ}

theorem central_small (h : Sharp p C K N) (hr : 0 < r)
    (hv : V C (-(K*μ p)) ≤ r^(4*N))
    (hu : V C (-(K*μ p))/μ p^(6*N+4) ≤ 1/((16:ℝ)^N*2)^2) :
    gain p C (-(K*μ p)) (K*μ p) ≤ r^2 := by
  have hp := h.field.scale
  have he := central h
  have h₀ := pos_V h.orbit.2 (-(K*μ p))
  have hm : V C (-(K*μ p)) ≤ (r^2 * (μ p^3/16))^N * (μ p^2/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq (V C _)]
    apply (mul_le_mul hv ((div_le_iff₀ (by positivity)).mp hu) h₀.le (by positivity)).trans
    rw [show 4*N = 2*N*2 by omega,show 6*N+4 = 3*N*2+2*2 by omega,pow_add]
    simp only [pow_mul,mul_pow,div_pow]
    exact le_of_eq (by field_simp)
  have hg := gain_pos p C (-(K*μ p)) (K*μ p)
  have ht := le_of_mul_le_mul_right (he.trans hm) (by positivity : 0 < μ p^2/2)
  have hh := le_of_pow_le_pow_left₀ h.index.ne' (by positivity) ht
  exact le_of_mul_le_mul_right hh (by positivity : 0 < μ p^3/16)

theorem crossed (h : Sharp p C K N)
    (hi : gain p C (-1) (-(K*μ p)) ≤ Real.exp 4) (hr : 0 < r)
    (hv : V C (-1) ≤ r^(4*N))
    (hu : V C (-(K*μ p))/μ p^(6*N+4) ≤ 1/((16:ℝ)^N*2)^2) :
    gain p C (-1) 64 ≤ Real.exp 4 * r^2 := by
  have hp := h.field.scale
  have hk := h.wide
  have hm := le_mul_of_one_le_left hp.le (show 1 ≤ K by linarith only [hk])
  have hh := backward_mono h.orbit h.field.delta.le
    (show K*μ p ∈ Ici (0:ℝ) from hp.le.trans hm) (show (1:ℝ) ∈ Ici (0:ℝ) from zero_le_one) h.narrow
  have hg := central_small h hr (hh.trans hv) hu
  have he := outside h.orbit h.field
    (show K*μ p ∈ Icc (μ p) 64 from ⟨hm,h.narrow.trans (by norm_num)⟩)
  rw [gain_split h.orbit _ (K*μ p),gain_split h.orbit _ (-(K*μ p)) (K*μ p)]
  exact (mul_le_of_le_one_right (mul_nonneg (gain_pos _ _ _ _).le
    (gain_pos _ _ _ _).le) he).trans (mul_le_mul hi hg (gain_pos _ _ _ _).le (Real.exp_pos _).le)

theorem small_gain {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {d : ℕ → Shot}
    (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Upper.Passage (p i) (C i) (b i) (d i)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, c*μ (p i) ≤ (p i).a₁ →
      gain (p i) (C i) (-1) 64 ≤ Real.exp 4 * G (p i) (Upper.r (d i))^2 := by
  obtain ⟨K,N,hk,hn,hs⟩ := sharp h hc
  have ht := flat h (show 0 ≤ K by linarith only [hk]) (6*N+4)
  filter_upwards [hs,pre_bound h,entry h hb hd (by positivity : 0 < 4*N),
    ht.eventually_lt_const (by positivity : 0 < 1/((16:ℝ)^N*2)^2)] with i hi hj hl hm
  intro he
  have hf := hi he
  exact crossed hf (hj _ ⟨mul_le_mul_of_nonneg_right hk hf.field.scale.le,hf.narrow⟩)
    (hl.1 _ le_rfl) hl.2.2.1.le hm.le

end DH5.Infinity
end
