module

public import Solution.Slanted

/-! ### Composition at an intermediate vertical section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open intervalIntegral
variable {a b c L M U V K : ℝ} {u g h f q J I : ℝ → ℝ} {X : QuadField} {Z : ChartMap}

theorem amplitude_pos (g : ℝ → ℝ) (a b : ℝ) : 0 < amplitude g a b := Real.exp_pos _

theorem reverse_amp (g : ℝ → ℝ) (a b : ℝ) :
    amplitude g a b * amplitude g b a = 1 := by
  rw [amplitude,amplitude,← Real.exp_add,integral_symm,neg_add_cancel,Real.exp_zero]

theorem amplify (ha : a ≤ c) (hb : c ≤ b) (hg : ContinuousOn g (Icc a b)) :
    amplitude g a c * amplitude g c b = amplitude g a b := by
  have hh := hg.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (ha.trans hb)
  rw [amplitude,amplitude,amplitude,← Real.exp_add]
  have ht : c ∈ uIcc a b := by rw [uIcc_of_le (ha.trans hb)]; exact ⟨ha,hb⟩
  rw [integral_add_adjacent_intervals (hh.mono_set (uIcc_subset_uIcc_left ht))
    (hh.mono_set (uIcc_subset_uIcc_right ht))]

theorem distort (ha : a ≤ c) (hb : c ≤ b) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) :
    amplitude g a c*(distortion g h c b-distortion g h c a) = distortion g h a b := by
  have hac : a ≤ b := ha.trans hb
  have h₁ := hg.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hac
  have hc : ContinuousOn (amplitude g c) (Icc a b) := by
    have ht : c ∈ uIcc a b := by rw [uIcc_of_le hac]; exact ⟨ha,hb⟩
    have hx : ContinuousOn g (uIcc a b) := by rwa [uIcc_of_le hac]
    have hd := continuousOn_primitive_interval (μ := MeasureTheory.volume) hx.integrableOn_uIcc
    rw [← uIcc_of_le hac]
    apply (hd.sub (continuousOn_const (c := ∫ t in a..c, g t))).rexp.congr
    intro t he
    simp only [amplitude,Pi.sub_apply]
    rw [← integral_add_adjacent_intervals
      (h₁.mono_set (uIcc_subset_uIcc_left ht)) (h₁.mono_set (uIcc_subset_uIcc ht he)),
      add_sub_cancel_left]
  have h₂ := (hh.mul hc).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hac
  have ht : c ∈ uIcc a b := by rw [uIcc_of_le hac]; exact ⟨ha,hb⟩
  change IntervalIntegrable (fun t => h t * amplitude g c t) _ _ _ at h₂
  rw [distortion,distortion,distortion,integral_symm (a := a) (b := c),sub_neg_eq_add,add_comm,
    integral_add_adjacent_intervals
    (h₂.mono_set (uIcc_subset_uIcc_left ht)) (h₂.mono_set (uIcc_subset_uIcc_right ht)),
    ← integral_const_mul]
  apply integral_congr
  intro t he
  have hd : uIcc c t ⊆ uIcc a b := uIcc_subset_uIcc ht he
  dsimp only [amplitude]
  rw [mul_left_comm,← Real.exp_add,integral_add_adjacent_intervals
    (h₁.mono_set (uIcc_subset_uIcc_left ht)) (h₁.mono_set hd)]

structure Link (X : QuadField) (A B : ℝ → Point) (a b : ℝ) (f : ℝ → ℝ)
    (L M : ℝ) : Prop where
  route : Route X A B a f
  endpoint : f a = b
  first : deriv f a = L
  second : bend f a = M

theorem link (ha : a ≤ c) (hb : c ≤ b) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b))
    (hf : Hit ((-1:ℝ) • X) Z c a u I g h L U f) (hq : Hit X Z c b u J g h M V q) :
    ∃ τ, Link X (fun t => Z t (I t)) (fun t => Z t (J t)) a b τ
      (L*amplitude g a b/M) (V*(L*amplitude g a b/M)-U-L*distortion g h a b) := by
  have hn := left_ne_zero_of_mul (hf.first.trans_ne (neg_ne_zero.mpr (amplitude_pos _ _ _).ne'))
  have hm := left_ne_zero_of_mul (hq.first.trans_ne (neg_ne_zero.mpr (amplitude_pos _ _ _).ne'))
  have hM := right_ne_zero_of_mul (hq.first.trans_ne (neg_ne_zero.mpr (amplitude_pos _ _ _).ne'))
  obtain ⟨v,hv⟩ := hf.route.1.inverse hn
  have hr := hf.route.inverse hv
  rw [smul_smul,neg_mul_neg,one_mul,one_smul,hf.endpoint] at hr
  have he := hv.inv
  have hi := hv.first
  have hs := hv.second
  rw [hf.endpoint] at he hi hs
  have ho := hq.route
  rw [← he] at ho
  have hd : deriv v a = -L*amplitude g a c := by
    apply mul_left_cancel₀ hn
    rw [hi,mul_inv_cancel₀ hn,← mul_assoc,mul_neg,hf.first]
    have := reverse_amp g c a
    linarith only [this]
  have hd' : deriv q (v a)*deriv v a = L*amplitude g a b/M := by
    rw [he,hd,← amplify ha hb hg,eq_div_iff hM]
    linear_combination -L*amplitude g a c*hq.first
  refine ⟨q ∘ v,ho.comp hr,by rw [comp_apply,he,hq.endpoint],?_,?_⟩
  · rw [d_comp ho.1 hr.1,hd']
  rw [bend_comp ho.1 hr.1 (by rwa [he]) (hi.trans_ne (inv_ne_zero hn)),← hd',he,hq.second]
  have ht : bend v a = -bend f (u c)*deriv v a := by
    rw [hi,← hs]; field_simp
  rw [ht,hf.second]
  have hx : deriv f (u c)*deriv v a = 1 := by rw [hi,mul_inv_cancel₀ hn]
  rw [hd] at hx ⊢
  linear_combination -L * distort ha hb hg hh - U * hx

end DH5.Scalar
end
