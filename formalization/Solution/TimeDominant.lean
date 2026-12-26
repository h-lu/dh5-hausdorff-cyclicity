module

public import Solution.TimeFast

/-! ### The extra logarithmic distance contradicts the time inequality -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Times

namespace Comparison
variable {p a b r s T U C : ℝ} {x y : ℝ → ℝ}
variable (e : Comparison p a b r s T U C x y)
include e

theorem fast (h : 100*b ≤ p) : False := by
  obtain ⟨m,hm,hu,hs,he,ha,hb⟩ := e.root h
  have hp : 0 < p := by linarith only [h,e.bpos]
  have ht := left_fast e.left hp hm hs (by linarith only [hu,e.large]) he ha
  have ht' := right_fast e.right hp hm hs (by linarith only [hu]) he ha
  have h₁ : speed p a b 1 ≤ 2*p := by
    simp only [speed,div_one,one_pow]
    linarith only [h,hb,hp,mul_le_mul_of_nonneg_left hu hp.le]
  have h₂ : p/2 ≤ speed p (-a) b r := by
    have hn : -p/2 ≤ -a/r := by
      rw [le_div_iff₀ e.R]
      linarith only [hb,hp,mul_le_mul_of_nonneg_left hu hp.le,
        mul_le_mul_of_nonneg_left e.large hp.le]
    unfold speed
    linarith only [hn,div_pos e.bpos (pow_pos e.R 2)]
  have h₃ : 2*speed p a b 1/speed p (-a) b r ≤ 8 := by
    rw [div_le_iff₀ e.left.top]
    linarith only [h₁,h₂]
  have h₄ : Real.log (2*speed p a b 1/speed p (-a) b r) ≤ 8 :=
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos (by norm_num) e.right.top) e.left.top)).trans
      (by linarith only [h₃])
  have h₅ : T-U ≤ C+2*Real.log r+8 := by linarith only [e.time,h₄]
  linarith only [ht,ht',Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),mul_le_mul_of_nonneg_left h₅ hp.le,
    mul_le_mul_of_nonneg_right e.small_p (show 0 ≤ C+2*Real.log r+8 by
      linarith only [e.cost,e.far']),e.cost,e.far]

theorem bounded (h : p ≤ 100*b) : |a| ≤ 101*b ∧ speed p a b 1 ≤ 202*b := by
  simp only [speed,div_one,one_pow,abs_le]
  exact ⟨⟨by linarith only [e.low,e.bpos],by linarith only [e.control,h]⟩,
    by linarith only [e.control,h]⟩

theorem distance (h : p ≤ 100*b) : Real.log r ≤ 203*(b*T) := by
  obtain ⟨t,ht,h₁⟩ := e.left.at_value (show (1:ℝ) ∈ Icc s r by
    constructor <;> linarith only [e.early,e.large])
  have hh := Core.climb (f := fun z => Real.log (x z)) (K := -(203*b)) ht.1 (by
    intro z hz
    have hi : z ∈ Icc 0 T := ⟨hz.1,hz.2.trans ht.2⟩
    have hp := e.left.pos z hi
    have hv : 1 ≤ x z := h₁.symm.le.trans (e.left.monotone hz.1 ht.2 hz.2)
    refine ⟨_,e.left.log z hi,neg_le_neg ?_⟩
    have h₂ : -a/x z ≤ 101*b :=
      (le_abs_self _).trans (by
        rw [abs_div,abs_neg,abs_of_pos hp]
        exact (div_le_self (abs_nonneg _) hv).trans (e.bounded h).1)
    unfold speed
    linarith only [h,h₂,div_le_self e.bpos.le (one_le_pow₀ hv (n := 2)),e.bpos])
  rw [e.left.start,h₁,Real.log_one] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left ht.2 e.bpos.le]

end Comparison

end DH5.Line.Times
end
