module

public import Solution.CentralStrip

/-! ### Two independent bounds on the height through the regular turn -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope intervalIntegral

def cost (K : ℝ) := Real.exp (4*K^2)

theorem Strip.height {p : Params} {C : Orbit} {K s : ℝ} (h : Strip p C K)
    (hs : s ∈ Icc (-(K*μ p)) (K*μ p)) : V C s ≤ cost K * V C (-(K*μ p)) := by
  have hp := h.pos
  have hm := h.field.scale
  have hh := integral_mono_on (g := fun _ => 2*K/μ p) hs.1
    ((speed_cont h.orbit).intervalIntegrable _ _ (μ := MeasureTheory.volume))
    intervalIntegrable_const (fun t ht => h.speed_bound ⟨ht.1,ht.2.trans hs.2⟩)
  rw [change h.orbit,integral_const,smul_eq_mul] at hh
  have hu : (s- -(K*μ p))*(2*K/μ p) ≤ 4*K^2 :=
    calc
      _ ≤ (K*μ p- -(K*μ p))*(2*K/μ p) := by gcongr; exact hs.2
      _ = _ := by field_simp; ring
  have hv := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (hh.trans hu))
  rwa [Real.exp_add,exp_value h.orbit.2,exp_value h.orbit.2] at hv

variable {p : ℕ → Params} {C : ℕ → Orbit} {K : ℝ}

theorem height_cost (h : Sequence p C 0) (hk : 0 < K) (N : ℕ) :
    Tendsto (fun i => cost K * V (C i) (-(K*μ (p i))) / μ (p i)^N) atTop (𝓝 0) := by
  simp_rw [mul_div_assoc]
  simpa only [mul_zero] using! (flat h hk.le N).const_mul (cost K)

theorem cubic_cost (h : Sequence p C 0) {b : ℕ → ℝ} {d : ℕ → Track.Shot}
    (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Upper.Passage (p i) (C i) (b i) (d i)) (K : ℝ) :
    ∀ᶠ i in atTop, cost K * V (C i) (-1) ≤ G (p i) (Upper.r (d i))^4 := by
  have ht := (Upper.cubic_limit h (Upper.slope_limit h hb hd)).const_mul (cost K)
  rw [mul_zero] at ht
  filter_upwards [entry h hb hd (by decide : 0 < 5),ht.eventually_lt_const one_pos]
    with i hi hj
  apply (mul_le_mul_of_nonneg_left hi.2.2.1.le (Real.exp_pos _).le).trans
  rw [pow_succ _ 4,mul_comm (_^4),← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hj.le

structure Center (p : Params) (C : Orbit) (t g : ℝ) : Prop where
  short : t < 1
  pos : 0 < t
  sign : ∀ s ∈ Icc (-1:ℝ) t, Thin p C s (g^2)
  height : V C t ≤ μ p^8

theorem Bad.center (h : Bad p C) {b : ℕ → ℝ} {d : ℕ → Track.Shot}
    (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Upper.Passage (p i) (C i) (b i) (d i)) (hk : 128 ≤ K) :
    ∀ᶠ i in atTop, Center (p i) (C i) (K*μ (p i)) (G (p i) (Upper.r (d i))) := by
  have hp : 0 < K := by linarith only [hk]
  have ht := (mu_limit h.toSequence).const_mul K
  rw [mul_zero] at ht
  filter_upwards [h.strip hk,negative h.toSequence,ht.eventually_lt_const one_pos,
    H_bound h.toSequence,cubic_cost h.toSequence hb hd K,
    (height_cost h.toSequence hp 8).eventually_lt_const (by norm_num : (0:ℝ)<1/16)]
    with i hi hj hl hH hc hm
  have hu := hi.field.scale
  rw [div_lt_iff₀ (by positivity)] at hm
  refine ⟨hl,hi.radius,?_,(hi.height (right_mem_Icc.mpr (neg_le_self hi.radius.le))).trans
    (hm.le.trans (mul_le_of_le_one_left (by positivity) (by norm_num)))⟩
  intro s hs
  have hh : V (C i) (-1) ≤ G (p i) (Upper.r (d i))^4 :=
    (le_mul_of_one_le_left (pos_V (h.orbit i).2 _).le
      (show 1 ≤ cost K from Real.one_le_exp_iff.mpr (by positivity))).trans hc
  rcases le_total s (-(K*μ (p i))) with ha|ha
  · have hs' := hj s ⟨hs.1,ha.trans (neg_le_neg (mul_le_mul_of_nonneg_right hk hu.le))⟩
    have hb' : Real.sqrt (V (C i) (-1)) ≤ G (p i) (Upper.r (d i))^2 := by
      rw [Real.sqrt_le_iff]; exact ⟨sq_nonneg _,by linarith only [hh]⟩
    exact ⟨hs'.sign,hs'.bounded,hs'.flat.trans (by gcongr)⟩
  have hz := hi.sign s ⟨ha,hs.2⟩
  have hv := hi.height ⟨ha,hs.2⟩
  have hw := backward_mono hi.orbit hi.field.delta.le
    (show K*μ (p i) ∈ Ici (0:ℝ) from hi.radius.le) (show (1:ℝ) ∈ Ici (0:ℝ) from zero_le_one)
    hi.small
  have he := hv.trans ((mul_le_mul_of_nonneg_left hw (show 0 ≤ cost K from (Real.exp_pos _).le)).trans hc)
  refine ⟨hz.trans_lt (by have := sq_pos_of_pos hu; linarith only [this]),
    hH _ ⟨hs.1,hs.2.trans hl.le⟩,?_⟩
  have hh' : V (C i) s ≤ (G (p i) s^2)^2 := by
    have hy := pow_le_pow_left₀ (show 0 ≤ μ (p i)^2/2 by positivity)
      (show μ (p i)^2/2 ≤ -G (p i) s by linarith only [hz]) 4
    linarith only [hv,hm,hy]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (V _ _)]
  exact mul_le_mul (he.trans_eq (by ring)) hh' (pos_V hi.orbit.2 _).le (by positivity)

end DH5.Infinity
end
