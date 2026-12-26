module

public import Solution.ArrivalJet
public import Solution.ScalarBounds

/-! ### Uniform exponential estimates for terminal-value problems -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

def decay (b t : ℝ) := b * Real.exp (-t/4)

variable {T b c t : ℝ} {u f : ℝ → ℝ}

theorem decay_d (b t : ℝ) : HasDerivAt (decay b) (-decay b t / 4) t := by
  convert! (((hasDerivAt_id' t).neg.div_const 4).exp.const_mul b) using 1
  simp only [decay,Pi.neg_apply]; ring

theorem decay_zero (b : ℝ) : decay b 0 = b := by simp [decay]

theorem decay_pos (hb : 0 < b) (t : ℝ) : 0 < decay b t := mul_pos hb (Real.exp_pos _)

theorem decay_mono (hb : b ≤ c) (t : ℝ) : decay b t ≤ decay c t :=
  mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

theorem decay_le (hb : 0 ≤ b) (ht : 0 ≤ t) : decay b t ≤ b :=
  mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr (by linarith))

theorem decay_mul (a b t : ℝ) : decay (a*b) t = a*decay b t := by unfold decay; ring

theorem upper (_hT : 0 ≤ T) (hb : 0 < b)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (f t) t)
    (hf : ∀ t ∈ Icc 0 T, 0 ≤ u t → -u t/8-decay b t ≤ f t)
    (hu : u T ≤ decay (16*b) T) : ∀ t ∈ Icc 0 T, u t ≤ decay (16*b) t := by
  let d := fun t : ℝ => Real.exp (t/8)
  have he (t) : 0 < d t := Real.exp_pos _
  let g := fun t => d t*(u t-decay (16*b) t)
  have hg (s) (hs : s ∈ Icc 0 T) :
      HasDerivAt g (d s/8*(u s-decay (16*b) s)+d s*(f s - -decay (16*b) s/4)) s := by
    convert! ((hasDerivAt_id' s).div_const 8).exp.mul ((hd s hs).sub (decay_d (16*b) s)) using 1
    dsimp [d]; ring
  intro t ht
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  have h : g t ≤ 0 := by
    apply nonpos_at_left ht.2
    · exact fun s hs => (hg s (hsub hs)).continuousAt.continuousWithinAt
    · exact mul_nonpos_of_nonneg_of_nonpos (he _).le (sub_nonpos.mpr hu)
    intro s hs hpos
    have hp := pos_of_mul_pos_right hpos (he s).le
    have hr := hf s (hsub (Ico_subset_Icc_self hs))
      ((decay_pos (by positivity) s).le.trans (sub_pos.mp hp).le)
    refine ⟨_,hg _ (hsub (Ico_subset_Icc_self hs)),?_⟩
    rw [decay_mul]
    linarith only [mul_le_mul_of_nonneg_left hr (he s).le,mul_pos (he s) (decay_pos hb s)]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (he t))

theorem estimate (hT : 0 ≤ T) (hb : 0 < b)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (f t) t)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ |u t|/8+decay b t)
    (hu : |u T| ≤ decay (16*b) T) : ∀ t ∈ Icc 0 T, |u t| ≤ decay (16*b) t := by
  have h₁ : ∀ t ∈ Icc 0 T, u t ≤ decay (16*b) t := by
    apply upper hT hb hd _ (abs_le.mp hu).2
    intro t ht hp
    have hh := (abs_le.mp (hf t ht)).1
    rw [abs_of_nonneg hp] at hh
    linarith only [hh]
  have h₂ : ∀ t ∈ Icc 0 T, -u t ≤ decay (16*b) t := by
    apply upper hT hb (u := fun t => -u t) (f := fun t => -f t)
      (fun _ ht => (hd _ ht).neg) _ ((neg_le_abs _).trans hu)
    intro t ht hp
    have hh := (abs_le.mp (hf t ht)).2
    rw [abs_of_nonpos (neg_nonneg.mp hp)] at hh
    linarith only [hh]
  exact fun s hs => abs_le.mpr ⟨neg_le.mp (h₂ s hs),h₁ s hs⟩

theorem signed (hT : 0 ≤ T) (hb : 0 < b)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt u (f t) t)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ |u t|/8+decay b t)
    (hu : |u T| ≤ decay (16*b) T) : |u 0| ≤ 16*b := by
  simpa only [decay_zero] using estimate hT hb hd hf hu 0 (left_mem_Icc.mpr hT)

end DH5.Track
end
