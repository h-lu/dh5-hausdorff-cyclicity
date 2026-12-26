module

public import Solution.PairIntegral

/-! ### A one-sided estimate on a short initial interval of the paired integral -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior

open intervalIntegral

structure Failure (v : Row) : Prop where
  a : 0 < v.a
  b : 0 < v.b
  small : 64*v.b ≤ v.a
  q : ∀ z ≥ 0, 0 < v.q z
  rev : ∀ z ≥ 0, 0 < v.rev z
  fail : ¬v.Strict

def Row.stop (v : Row) := v.a/(8*v.K)

namespace Failure
variable {v : Row} {z : ℝ} (f : Failure v)
include f

theorem bound : 0 < v.a ∧ v.a ≤ v.K := by
  refine ⟨f.a,?_⟩
  unfold Row.K
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem pos : 0 < v.K := f.a.trans_le f.bound.2

theorem range : 0 < v.stop ∧ v.stop ≤ 1/8 := by
  have ha := f.a
  have hp := f.pos
  rw [Row.stop,div_le_div_iff₀ (by positivity) (by norm_num)]
  exact ⟨by positivity,by linarith only [f.bound.2]⟩

theorem nonneg (hz : z ∈ Icc (0:ℝ) 1) : 0 ≤ v.paired z := by
  have he : v.rev z - v.q z = (1-z)*((v.a-v.b)*(1-z)^2+
      (3*(v.a-v.b)-v.c+v.d)*z) := by unfold Row.rev Row.q; ring
  have hh : v.c-v.d ≤ 3*(v.a-v.b) := le_of_not_gt f.fail
  have hp : 0 ≤ 3*(v.a-v.b)-v.c+v.d := by linarith only [hh]
  have ha : 0 ≤ v.a-v.b := by linarith only [f.small,f.b]
  have h₀ := hz.1
  have h₁ := sub_nonneg.mpr hz.2
  have hm : v.q z ≤ v.rev z := sub_nonneg.mp (he ▸ (by positivity :
    0 ≤ (1-z)*((v.a-v.b)*(1-z)^2+(3*(v.a-v.b)-v.c+v.d)*z)))
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left h₁ (f.q z h₀) hm)

theorem short (hz : z ∈ Icc 0 v.stop) :
    1/(4*(v.b+v.K*z)) ≤ v.paired z := by
  have hp := f.pos
  have ha := f.a
  have hb := f.b
  have h₀ := hz.1
  have h₁ := hz.2.trans f.range.2
  have ht := h₁.trans (by norm_num : (1:ℝ)/8 ≤ 1)
  have hk : v.K*z ≤ v.a/8 := by
    have hh := hz.2
    rw [Row.stop,le_div_iff₀ (by positivity)] at hh
    linarith only [hh]
  have h₂ := pow_le_of_le_one h₀ ht (by decide : (2:ℕ) ≠ 0)
  have h₃ := pow_le_of_le_one h₀ ht (by decide : (3:ℕ) ≠ 0)
  have hq : v.q z ≤ v.b+v.K*z := by
    unfold Row.q Row.K
    linarith only [mul_le_mul_of_nonneg_right (le_abs_self v.c) h₀,
      mul_le_mul (le_abs_self v.d) h₂ (sq_nonneg z) (abs_nonneg _),
      mul_le_mul_of_nonneg_left h₃ ha.le]
  have hr : v.a-v.K*z ≤ v.rev z := by
    unfold Row.rev Row.K
    linarith only [mul_le_mul_of_nonneg_right (neg_le_abs v.d) h₀,
      mul_le_mul (neg_le_abs v.c) h₂ (sq_nonneg z) (abs_nonneg _),
      mul_nonneg hb.le (pow_nonneg h₀ 3),mul_nonneg ha.le h₀]
  have hs : v.b+v.K*z ≤ v.a/4 := by linarith only [f.small,hk,ha]
  have hu : 2*(v.b+v.K*z) ≤ v.rev z := by linarith only [hr,hk,hs,ha]
  have hh : 0 < v.b+v.K*z := by positivity
  have hh' := sub_nonneg.mpr ht
  apply le_trans (b := (1-z)/(v.b+v.K*z) - (1-z)/(2*(v.b+v.K*z)))
  · field_simp; linarith only [h₁]
  exact sub_le_sub (div_le_div_of_nonneg_left hh' (f.q z h₀) hq)
    (div_le_div_of_nonneg_left hh' (by positivity) hu)

end Failure

end DH5.Exterior
end
