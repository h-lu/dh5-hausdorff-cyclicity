module

public import Solution.SharpTurn

/-! ### Error bounds for the logarithmic equation near the invariant axis -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.LogSlope

open Chart Infinity

structure Thin (p : Params) (C : Orbit) (s η : ℝ) : Prop where
  sign : G p s < 0
  bounded : |H p s| ≤ 4
  flat : V C s ≤ η*G p s^2

variable {p : Params} {C : Orbit} {s η : ℝ}

theorem Thin.bounds (ht : Thin p C s η) (h : marked (normalField p) 0 C) :
    |speed p C s + P p s/G p s| ≤ 4*η ∧ |jac p C s| ≤ 4*η ∧
    |second p s (value C s)| ≤ 4*η := by
  have hv := pos_V h.2 s
  have hm := mul_pos (M_pos p s) hv
  have hg := ht.sign
  have hd : 0 < width p C s := gap_pos h _
  have ha : |G p s| ≤ width p C s := by
    rw [abs_of_neg hg,width,gap]; linarith only [hm]
  have he : 0 ≤ η := (pos_of_mul_pos_left (hv.trans_le ht.flat) (sq_nonneg _)).le
  have hf : |H p s| *V C s ≤ 4*η*|G p s|^2 := by
    rw [sq_abs,mul_assoc]
    exact mul_le_mul ht.bounded ht.flat hv.le (by norm_num)
  have hh : |jac p C s| ≤ 4*η := by
    rw [jac_eq h,abs_div,abs_pow,abs_mul,abs_neg,abs_of_pos hv,abs_of_pos hd,
      div_le_iff₀ (by positivity)]
    exact hf.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha _) (by positivity))
  refine ⟨?_,hh,?_⟩
  · have heq : speed p C s + P p s/G p s = H p s*V C s/(width p C s*G p s) := by
      rw [speed_eq h]; field_simp [hg.ne]
      unfold width gap rise H m₁; ring
    rw [heq,abs_div,abs_mul,abs_mul,abs_of_pos hd,abs_of_pos hv,
      div_le_iff₀ (mul_pos hd (abs_pos.mpr hg.ne))]
    rw [sq] at hf
    exact hf.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) (by positivity))
  rw [second,abs_mul]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) _) hh
  rw [exp_value h.2,abs_le]
  have hg' : 0 < gap p s (V C s) := hd
  have hr : 2*M p s*V C s/gap p s (V C s) ≤ 2 := by
    rw [div_le_iff₀ hg',gap]; linarith only [hg]
  have hl : 0 ≤ 2*M p s*V C s/gap p s (V C s) :=
    div_nonneg (by have := M_pos p s; positivity) hd.le
  constructor <;> linarith only [hr,hl]

variable {p : ℕ → Params} {C : ℕ → Orbit}

theorem H_bound (h : Sequence p C 0) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-1:ℝ) 1, |H (p i) s| ≤ 4 := by
  apply eventually_compact isCompact_Icc
  intro s hs
  have hc : Continuous (fun z : Upper.Pack × ℝ => H (Upper.unpack z.1) z.2) := by
    unfold H Upper.unpack M P G; fun_prop
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 s
  have ht : Tendsto Prod.fst l atTop := tendsto_fst
  have hu : Tendsto Prod.snd l (𝓝 s) := tendsto_snd
  have hl := (hc.continuousAt.tendsto.comp (((Upper.pack_limit h).comp ht).prodMk_nhds hu)).abs
  rw [show H (Upper.unpack 0) s = s by simp [H,M,P,G,Upper.unpack]] at hl
  exact (hl.eventually_lt_const ((abs_le.mpr hs).trans_lt (by norm_num : (1:ℝ) < 4))).mono
    fun _ hi => hi.le

theorem negative (h : Sequence p C 0) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-1:ℝ) (-(128*μ (p i))),
      Thin (p i) (C i) s (Real.sqrt (V (C i) (-1))) := by
  filter_upwards [incoming h (by norm_num : (0:ℝ) < 1/32) (by norm_num),
    barrier_start h (by decide : 0 < 4),H_bound h] with i hi hj hk
  intro s hs
  have hμ := hi.mu_pos
  have hs' : -s ∈ Icc (0:ℝ) 1 := by constructor <;> linarith only [hs.1,hs.2,hμ]
  obtain ⟨hg,hv⟩ := hi.cubic_barrier (by decide : 0 < 4) (by norm_num) hj.1 hj.2 hs'
    (by linarith only [hs.2])
  rw [neg_neg] at hg hv
  have hm := backward_mono hi.orbit hi.delta.le (show -s ∈ Ici (0:ℝ) from hs'.1)
    (show (1:ℝ) ∈ Ici (0:ℝ) from zero_le_one) hs'.2
  simp only [neg_neg] at hm
  refine ⟨hg,hk s ⟨hs.1,by linarith only [hs'.1]⟩,?_⟩
  have hp := pos_V hi.orbit.2 s
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (pos_V hi.orbit.2 _).le,sq (V (C i) s)]
  exact mul_le_mul hm (by linarith only [hv]) hp.le (pos_V hi.orbit.2 _).le

end DH5.LogSlope
end
