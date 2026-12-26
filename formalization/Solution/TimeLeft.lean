module

public import Solution.TimeDominant

/-! ### Controlling very small initial drift by time on the first half of the left side -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Times

variable {p a b r s T U C : ℝ} {x y : ℝ → ℝ}

theorem inv_diff {z : ℝ} (hr : 1000000000 ≤ r) (hz : r/2 ≤ z) (hu : z ≤ r) :
    0 ≤ 1/z-1/r ∧
    101*(1/z-1/r)+(1/z^2-1/r^2) ≤ 0.001*(Real.log r-Real.log z) := by
  have hp : 0 < r := by linarith only [hr]
  have hi : 1000000 ≤ z := by linarith only [hr,hz]
  have hj : 0 < z := by linarith only [hi]
  have h := Real.log_le_sub_one_of_pos (div_pos hj hp)
  rw [Real.log_div hj.ne' hp.ne'] at h
  have h₁ := sub_nonneg.mpr (one_div_le_one_div_of_le hj hu)
  have h₂ : 1000000*(1/z-1/r) ≤ Real.log r-Real.log z := by
    have hev : z*(1/z-1/r) = 1-z/r := by field_simp
    linarith only [h,hev,mul_le_mul_of_nonneg_right hi h₁]
  have h₃ : 1/z+1/r ≤ 2 := by
    rw [← one_add_one_eq_two]
    exact add_le_add (div_le_self zero_le_one (by linarith only [hi]))
      (div_le_self zero_le_one (by linarith only [hr]))
  have he : 1/z^2-1/r^2 = (1/z+1/r)*(1/z-1/r) := by ring
  exact ⟨h₁,by linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right h₃ h₁]⟩

theorem drift_bound {z : ℝ} (hr : 1000000000 ≤ r) (hz : r/2 ≤ z) (hu : z ≤ r)
    (hb : 0 < b) (ha : |a| ≤ 101*b) :
    speed p (-a) b z ≤ speed p (-a) b r+0.001*b*(Real.log r-Real.log z) := by
  have hh := inv_diff hr hz hu
  have h := mul_le_mul_of_nonneg_left hh.2 hb.le
  have h₁ := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans ha) hh.1
  unfold speed
  simp only [div_eq_mul_inv] at h h₁ ⊢
  linarith only [h,h₁]

namespace Comparison
variable (e : Comparison p a b r s T U C x y)
include e

theorem stall (h : p ≤ 100*b) :
    Real.log (1+b/speed p (-a) b r) ≤ 2000+0.001*b*T := by
  let D := speed p (-a) b r
  have hp : 0 < D := e.left.top
  have hb := e.bpos
  obtain ⟨t,ht,ha⟩ := e.left.at_value (show r/2 ∈ Icc s r by
    constructor <;> linarith only [e.early,e.large])
  let f := fun z => D+0.001*b*(Real.log r-Real.log (x z))
  have hf (z : ℝ) (hz : z ∈ Icc 0 T) : 0 < f z :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.log_le_log (e.left.pos z hz) (e.left.high z hz))))
  have hh := Core.upper (f := fun z => Real.log (f z)) (K := 0.001*b) ht.1 (by
    intro z hz
    have hi : z ∈ Icc 0 T := ⟨hz.1,hz.2.trans ht.2⟩
    have hv : r/2 ≤ x z := ha.symm.le.trans (e.left.monotone hz.1 ht.2 hz.2)
    have h₁ : speed p (-a) b (x z) ≤ f z :=
      drift_bound e.large hv (e.left.high _ hi) e.bpos (e.bounded h).1
    refine ⟨_,((((e.left.log z hi).const_sub (Real.log r)).const_mul (0.001*b)).const_add D).log
      (hf _ hi).ne',?_⟩
    rw [neg_neg,div_le_iff₀ (hf _ hi)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₀ : f 0 = D := by simp [f,e.left.start]
  rw [h₀,sub_zero] at hh
  have h₂ : 1/2 ≤ Real.log r-Real.log (x t) := by
    have h₃ := Real.log_le_sub_one_of_pos (div_pos (e.left.pos t ht) e.R)
    rw [Real.log_div (e.left.pos t ht).ne' e.R.ne',ha,div_right_comm,div_self e.R.ne'] at h₃
    rw [ha]; linarith only [h₃]
  have h₄ : 1+b/D ≤ 2000*f t/D := by
    rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
    unfold f; linarith only [hp,mul_le_mul_of_nonneg_left h₂ hb.le]
  have h₅ := Real.log_le_log (by positivity : 0 < 1+b/D) h₄
  rw [Real.log_div (by have := hf _ ht; positivity) hp.ne',
    Real.log_mul (by norm_num) (hf _ ht).ne'] at h₅
  change Real.log (1+b/D) ≤ _
  linarith only [h₅,hh,mul_le_mul_of_nonneg_left ht.2 hb.le,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2000)]

end Comparison

end DH5.Line.Times
end
