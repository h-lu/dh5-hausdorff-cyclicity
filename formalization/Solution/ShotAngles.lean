module

public import Solution.ShotSensitivity

/-! ### The angle band costs less than the prescribed translation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k B ε c d z η : ℝ} (S : Setup k)

def bias (ε : ℝ) := Real.exp (-S.ω/ε)

theorem bias_pos (ε : ℝ) : 0 < S.bias ε := Real.exp_pos _

theorem bias_zero : Tendsto S.bias (𝓝[>] 0) (𝓝 0) :=
  small_exp (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    eventually_mem_nhdsWithin S.margin.scale

theorem angles (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ Real.exp (-k/ε) →
      Models (c,ε^2,angleData ε β) ε β ∧ |angleData ε β| ≤ η ∧
      S.cost*(|angleData ε β|/ε^2) ≤ S.bias ε := by
  have hk := S.margin.scale.trans S.margin.below
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), 1/2 < Real.cos x :=
    Real.continuous_cos.continuousAt.eventually_const_lt (by norm_num)
  obtain ⟨r,hr,hh'⟩ := Metric.eventually_nhds_iff.mp hh
  have ht := flat hk 0
  simp only [pow_zero,div_one] at ht
  have hu := (flat hk 3).const_mul 2
  have hv := (flat (sub_pos.mpr S.margin.below) 5).const_mul (2*|S.cost|)
  rw [mul_zero] at hu hv
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually_lt_const hr,
    hu.eventually_lt_const hη,hv.eventually_lt_const one_pos] with ε he ht' hu' hv' β hb
  change 0 < ε at he
  have hc := hh' (y := β) (by simpa [Real.dist_eq] using hb.trans_lt ht')
  have hd := (angle_bound he hc.le).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num)) (pow_pos he _).le)
  rw [← mul_div_assoc] at hu'
  refine ⟨⟨he,by linarith,rfl,rfl⟩,hd.trans hu'.le,?_⟩
  refine (mul_le_mul (le_abs_self S.cost) (div_le_div_of_nonneg_right hd (sq_nonneg ε))
    (by positivity) (abs_nonneg _)).trans ?_
  have hl : Real.exp (-k/ε) = Real.exp (-(k-S.ω)/ε)*S.bias ε := by
    rw [bias,← Real.exp_add]; congr 1; ring
  rw [hl]
  convert! mul_le_mul_of_nonneg_right hv'.le (S.bias_pos ε).le using 1
  · ring
  rw [one_mul]

theorem angles_all (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ Real.exp (-k/ε) → ∀ c,
      Models (c,ε^2,angleData ε β) ε β ∧ |angleData ε β| ≤ η ∧
      S.cost*(|angleData ε β|/ε^2) ≤ S.bias ε := by
  filter_upwards [S.angles (c := 1) hη] with ε h β hb c
  obtain ⟨hm,ht⟩ := h β hb
  exact ⟨⟨hm.pos,hm.forward,rfl,rfl⟩,ht⟩

end DH5.Three.Setup
end
