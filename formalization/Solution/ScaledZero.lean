module

public import Solution.Balance

/-! ### The only horizontal scale compatible with a nonattracting orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Track

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {d : ℕ → Shot}

theorem required (h : Finite.Right p C b)
    (hd : ∀ᶠ i in atTop, Upper.Passage (p i) (C i) (b i) (d i))
    (hf : ∀ i, 1 ≤ floquetMultiplier (normalField (p i)) (C i)) :
    ∀ᶠ i in atTop, 0 < G (p i) (Upper.r (d i)) ∧
      G (p i) (Upper.r (d i)) ≤ LogSlope.gain (p i) (C i) (-1) 64 := by
  obtain ⟨z,hz,h₁,_⟩ := h.legs
  have h₂ := (Upper.flight_limits h.seq h.limit hd).1
  have h₃ := (Bottom.factor_zero h.seq).mul_const 64
  rw [zero_mul] at h₃
  filter_upwards [hz,hd,Upper.sections h.seq h.limit,Bottom.gate h.seq,Bottom.entry h.seq,
    entry h.seq h.limit hd one_pos,h₁.eventually_const_lt (Real.exp_pos _),
    h₂.eventually_const_lt zero_lt_one,(h₂.mul h₁).eventually_const_lt
      (by simp :
        (1:ℝ) < 1*Real.exp 65),h₃.eventually_lt_const one_pos]
    with i hi hj ha hp he hr hn ht hu hv
  have hg := hr.1 _ le_rfl
  have hs := (div_pos_iff_of_pos_right hg).mp ht
  have hh := Finite.balance (h.seq.orbit i) ha hp he hj hi hn hs (hf i)
  rw [div_mul_eq_mul_div,lt_div_iff₀ hg,one_mul] at hu
  exact ⟨hg,hu.le.trans (hh.trans (mul_le_of_le_one_right
    (LogSlope.gain_pos _ _ _ _).le hv.le))⟩

theorem sublinear (h : Sequence p C 0)
    (hf : ∀ i, 1 ≤ floquetMultiplier (normalField (p i)) (C i)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in atTop, (p i).a₁/μ (p i) < c := by
  obtain ⟨b,hb⟩ := Finite.choose h
  obtain ⟨d,hd⟩ := Upper.passages h hb.limit
  have hg := (Upper.cubic_limit h (Upper.slope_limit h hb.limit hd)).const_mul (Real.exp 4)
  rw [mul_zero] at hg
  filter_upwards [mu_positive h,required hb hd hf,small_gain h hb.limit hd hc,
    hg.eventually_lt_const one_pos] with i hi hu hs ht
  rw [div_lt_iff₀ hi]
  by_contra! hn
  linarith only [hu.2,hs hn,mul_lt_mul_of_pos_right ht hu.1]

theorem regular_scale (h : Sequence p C 0)
    (hf : ∀ i, 1 ≤ floquetMultiplier (normalField (p i)) (C i)) :
    Tendsto (fun i => (p i).a₁/μ (p i)) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, (p i).a₀ = -μ (p i)^2 := by
  have hs : Tendsto (fun i => ((p i).a₁/μ (p i),(p i).a₀/μ (p i)^2)) atTop (𝓝 (0,-1)) := by
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro l hl
    have hh := (mu_positive h).filter_mono hl
    obtain ⟨a,ha⟩ := finite_limit (f := fun i => (p i).a₀/μ (p i)^2) (K := 1) (by
      filter_upwards [hh] with i hi
      rw [abs_div,abs_pow,abs_of_pos hi,div_le_iff₀ (by positivity),one_mul]; exact a₀ _)
    obtain ⟨b,hb⟩ := finite_limit (f := fun i => (p i).a₁/μ (p i)) (K := 1) (by
      filter_upwards [hh] with i hi
      rw [abs_div,abs_of_pos hi,div_le_iff₀ hi,one_mul]; exact a₁ _)
    obtain ⟨_,hp,he⟩ := sign_scaled h hl ha hb
    have hz : b = 0 := by
      by_contra hn
      have ht := half_pos (hp.lt_of_ne (Ne.symm hn))
      have hu := le_of_tendsto hb (((sublinear h hf ht).filter_mono hl).mono fun _ hi => hi.le)
      linarith only [ht,hu]
    rw [← hz,← he hz]; exact hb.prodMk_nhds ha
  refine ⟨hs.fst_nhds,?_⟩
  have hu := hs.fst_nhds.abs
  have hv := hs.snd_nhds
  filter_upwards [hu.eventually_lt_const (by norm_num : |(0:ℝ)| < 1),hv.eventually_lt_const (by norm_num : (-1:ℝ) < 0),
    mu_positive h] with i hi hj hk
  change |(p i).a₁/μ (p i)| < 1 at hi
  change (p i).a₀/μ (p i)^2 < 0 at hj
  rw [abs_div,abs_of_pos hk,div_lt_iff₀ hk,one_mul] at hi
  rw [div_lt_iff₀ (by positivity),zero_mul] at hj
  rw [μ, max_eq_right (lt_max_iff.mp (show |(p i).a₁| < μ (p i) from hi)
    |>.resolve_left (lt_irrefl _) |>.le),Real.sq_sqrt (abs_nonneg _),abs_of_neg hj,neg_neg]

end DH5.Infinity
end
