module

public import Solution.CentralHeight

/-! ### A shrinking positive section and error bounds on the middle interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope Scalar intervalIntegral

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {d : ℕ → Track.Shot}

theorem Bad.middle (h : Bad p C) (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Upper.Passage (p i) (C i) (b i) (d i)) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ Tendsto (fun i => μ (p i)/t i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, Center (p i) (C i) (t i) (G (p i) (Upper.r (d i))) := by
  let P := fun i ε => ∃ t : ℝ, t < ε ∧ μ (p i) ≤ ε*t ∧
    Center (p i) (C i) t (G (p i) (Upper.r (d i)))
  have hh (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop, P i ε := by
    let K := max 128 (1/ε)
    have hk : 128 ≤ K := le_max_left _ _
    have hn : 1 ≤ ε*K := (div_le_iff₀' he).mp (le_max_right _ _)
    have ht := (mu_limit h.toSequence).const_mul K
    rw [mul_zero] at ht
    filter_upwards [ht.eventually_lt_const he,h.center hb hd hk] with i hi hj
    refine ⟨_,hi,?_,hj⟩
    rw [← mul_assoc]; exact le_mul_of_one_le_left (nonneg _) hn
  obtain ⟨e,he,hh'⟩ := shrinking_choice hh
  obtain ⟨t,ht⟩ := select_tail (P := fun i t => t < e i ∧ μ (p i) ≤ e i*t ∧
    Center (p i) (C i) t (G (p i) (Upper.r (d i)))) (hh'.mono fun _ hi => hi.2)
  exact ⟨t,squeeze_zero' (ht.mono fun _ hi => hi.2.2.pos.le) (ht.mono fun _ hi => hi.1.le) he,
    squeeze_zero' (ht.mono fun _ hi => div_nonneg (nonneg _) hi.2.2.pos.le)
      (ht.mono fun _ hi => (div_le_iff₀ hi.2.2.pos).mpr hi.2.1) he,
    ht.mono fun _ hi => hi.2.2⟩

def middleMap (p : Params) (t : ℝ) := transfer (rhs p) (-1) t
def jump (p : Params) (C : Orbit) (t : ℝ) :=
  value C t - value C (-1) + ∫ s in (-1:ℝ)..t, P p s/G p s

variable {p : Params} {C : Orbit} {t g : ℝ}

theorem Center.bound (h : Center p C t g) (hc : marked (normalField p) 0 C) :
    |jump p C t| ≤ 8*g^2 ∧
    |Real.log (deriv (middleMap p t) (value C (-1)))| ≤ 8*g^2 ∧
    |bend (middleMap p t) (value C (-1))| ≤ 8*g^2*Real.exp (8*g^2) := by
  have ht : -1 < t := (by norm_num : (-1:ℝ) < 0).trans h.pos
  have he := LogSlope.act hc ht
  have hi := uIcc_of_le ht.le
  have hh : |t- -1| ≤ 2 := by
    rw [abs_of_pos (sub_pos.mpr ht)]; linarith only [h.short]
  have hj (s) (hs : s ∈ uIcc (-1:ℝ) t) := (h.sign s (hi ▸ hs)).bounds hc
  have hk : 4*g^2*|t- -1| ≤ 8*g^2 := by
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg g)]
  refine ⟨?_,?_,?_⟩
  · have hg : ContinuousOn (fun s => P p s/G p s) (uIcc (-1) t) :=
      ContinuousOn.div (by unfold P; fun_prop) (by unfold G; fun_prop)
        (fun s hs => (h.sign s (hi ▸ hs)).sign.ne)
    rw [jump,← change hc,← integral_add ((speed_cont hc).intervalIntegrable _ _) hg.intervalIntegrable]
    exact (short_integral fun _ hs => (hj _ hs).1).trans hk
  · rw [middleMap,he.first,Real.log_exp]
    exact (short_integral fun _ hs => (hj _ hs).2.1).trans hk
  rw [middleMap,he.second]
  apply le_trans (short_integral (K := 4*g^2 * Real.exp (8*g^2)) _)
  · rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
  intro s hs
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (hj _ hs).2.2
    ((partial_amplitude (g := LogSlope.jac p C) (fun _ hu => (hj _ hu).2.1)
      (by positivity) hs).trans (Real.exp_le_exp.mpr hk)) (Real.exp_pos _).le (by positivity)

end DH5.Infinity
end
