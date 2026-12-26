module

public import Solution.ThinPassage

/-! ### Breaking the scalar derivative into the incoming, central and outgoing factors -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.LogSlope

open Chart Infinity intervalIntegral

variable {p : Params} {C : Orbit} {a b c K : ℝ} {N : ℕ}

theorem gain_pos (p : Params) (C : Orbit) (a b : ℝ) : 0 < gain p C a b := Real.exp_pos _

theorem gain_split (h : marked (normalField p) 0 C) (a b c : ℝ) :
    gain p C a c = gain p C a b * gain p C b c := by
  have hc := (jac_cont h).intervalIntegrable (μ := MeasureTheory.volume)
  rw [gain,← integral_add_adjacent_intervals (hc a b) (hc b c),Real.exp_add]
  rfl

theorem gain_le (h : marked (normalField p) 0 C) (hab : a ≤ b)
    (hj : ∀ s ∈ Icc a b, jac p C s ≤ c) :
    gain p C a b ≤ Real.exp ((b-a)*c) := by
  have hc := (jac_cont h).intervalIntegrable a b (μ := MeasureTheory.volume)
  apply Real.exp_le_exp.mpr
  simpa using! integral_mono_on (g := fun _ => c) hab hc intervalIntegrable_const hj

theorem pre_bound {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (128*μ (p i)) 1, gain (p i) (C i) (-1) (-t) ≤ Real.exp 4 := by
  have hn := negative_limit h (s := fun _ => -1) tendsto_const_nhds (by norm_num)
  have ht : Tendsto (fun i => Real.sqrt (V (C i) (-1))) atTop (𝓝 0) := by simpa using! hn.sqrt
  filter_upwards [negative h,ht.eventually_lt_const one_pos,mu_positive h] with i hi hj hk
  intro t hh
  have h₀ : 0 ≤ t := (by positivity : 0 ≤ 128*μ (p i)).trans hh.1
  apply le_trans (gain_le (h.orbit i) (neg_le_neg hh.2) (c := 4) _)
  · exact Real.exp_le_exp.mpr (by linarith only [h₀])
  intro s hs
  have hu := (hi s ⟨hs.1,hs.2.trans (neg_le_neg hh.1)⟩).bounds (h.orbit i)
  exact (le_abs_self _).trans (hu.2.1.trans (by linarith only [hj]))

theorem central (h : Sharp p C K N) :
    (gain p C (-(K*μ p)) (K*μ p)*(μ p^3/16))^N * (μ p^2/2) ≤ V C (-(K*μ p)) := by
  have hp := h.field.scale
  have hh : 1 ≤ K := by linarith only [h.wide]
  have ht := le_mul_of_one_le_left hp.le hh
  have hk := hp.trans_le ht
  have hc := gain_bound h.orbit (neg_le_self hk.le) N
    (fun _ hs => central_sign h.orbit h.field hs h.narrow (h.grows _ hs))
  obtain ⟨hv,hw⟩ := outgoing h.orbit h.field h.small
    (show K*μ p ∈ Icc (μ p) 64 from ⟨ht,h.narrow.trans (by norm_num)⟩) h.crosses
  have hg := gain_pos p C (-(K*μ p)) (K*μ p)
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hw hg.le) N) hv (by positivity)
    (pow_nonneg (mul_nonneg hg.le (gap_pos h.orbit _).le) _)) (hc.trans ?_)
  exact mul_le_of_le_one_left (pos_V h.orbit.2 _).le
    (pow_le_one₀ (gap_pos h.orbit _).le h.inwards)

end DH5.LogSlope
end
