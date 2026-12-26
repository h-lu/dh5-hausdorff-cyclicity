module

public import Solution.UpperPassage

/-! ### Arbitrary powers of the speed versus the time of transit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

variable {y w g : ℝ → ℝ} {T : ℝ}

theorem Crosses.exp_le (h : Crosses y w g T) {N : ℕ} (hn : 0 < N)
    (hg : ∀ t ∈ Icc 0 T, |g t| ≤ 1/(2*N)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Real.exp (-T) ≤ (8*N*|w t|)^N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have ht' := h.time
  obtain ⟨r,hr,he⟩ := h.middle
  obtain ⟨b,hb,hb'⟩ := growth h.speed hg _ _ ht (Ioo_subset_Icc_self hr) h.cont
  have hd : |r-t| ≤ T := abs_le.mpr
    ⟨by linarith only [hr.1,ht.2],by linarith only [hr.2,ht.1]⟩
  have hb₁ : Real.exp b ≤ Real.exp (T/(2*N)) := by
    rw [Real.exp_le_exp]
    apply hb.2.trans
    rw [one_div,inv_mul_eq_div]; gcongr
  have hb₂ : T ≤ 2*N*Real.exp (T/(2*N)) :=
    (div_le_iff₀' (by positivity)).mp (le_trans (le_add_of_nonneg_right zero_le_one)
      (Real.add_one_le_exp _))
  have hh : 1/4 ≤ T*(Real.exp b*|w t|) := by
    rw [← abs_of_pos (Real.exp_pos b),← abs_mul,← hb',he,abs_div,abs_of_pos h.time,
      mul_div_cancel₀ _ h.time.ne']
    exact h.distance
  have hj := mul_le_mul hb₂ (mul_le_mul_of_nonneg_right hb₁ (abs_nonneg (w t)))
    (by positivity) (by positivity)
  have hk : Real.exp (-T/N) ≤ 8*N*|w t| := by
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity),
      show Real.exp (T/N) = Real.exp (T/(2*N))*Real.exp (T/(2*N)) by
        rw [← Real.exp_add]; congr 1; ring]
    linarith only [hh,hj]
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le hk N
  rwa [← Real.exp_nat_mul,mul_div_cancel₀ _ hn'.ne'] at hu

theorem Crosses.range (h : Crosses y w g T) (hn : y 0 < y T) (t : ℝ) (ht : t ∈ Icc 0 T) :
    y t ∈ Icc (y 0) (y T) := by
  have hm := (h.monotone hn).monotoneOn
  exact ⟨hm (left_mem_Icc.mpr h.time.le) ht ht.1,hm ht (right_mem_Icc.mpr h.time.le) ht.2⟩

end DH5.Track
end
