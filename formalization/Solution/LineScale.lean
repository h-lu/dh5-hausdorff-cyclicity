module

public import Solution.SideTrajectory

/-! ### A positive scale for the central arc and uniform bounds on the side coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

def unit (p : Params) (c : ℝ) := scaleCube p c ^ (3⁻¹:ℝ)

structure Scale (p : Params) (c u : ℝ) : Prop where
  root : GSimple p c
  pos : 0 < u
  small : u ≤ 1/2
  cube : u^3 = scaleCube p c
  linear : |d p c| ≤ u
  constant : |j p c| ≤ u^2
  shift : |h p c| ≤ u^3
  full : |d p c| = u ∨ |j p c| = u^2 ∨ |h p c| = u^3
  cross : |B p c| ≤ 3
  pure : |C p c| ≤ 2
  normal : |f p c| ≤ 2

variable {p : ℕ → Params} {c : ℕ → ℝ} {Γ : ℕ → Orbit} (e : Along p Γ c)
include e

theorem Along.shrink : Tendsto (fun i => unit (p i) (c i)) atTop (𝓝 0) := by
  have hh := e.small.rpow_const (p := (3⁻¹:ℝ)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (3⁻¹:ℝ) ≠ 0)] at hh
  exact hh

theorem Along.scales : ∀ᶠ i in atTop, Scale (p i) (c i) (unit (p i) (c i)) := by
  filter_upwards [e.simple,e.pos,e.shrink.eventually_lt_const (half_pos one_pos),
    e.lim.cross.abs.eventually_lt_const (by norm_num : |(2:ℝ)| < 3),
    e.lim.pure.abs.eventually_lt_const (by norm_num : |(-1:ℝ)| < 2),
    e.lim.normal.abs.eventually_lt_const (by norm_num : |(1:ℝ)| < 2)] with i hi hp hs hb hc hf
  let u := unit (p i) (c i)
  have hu : 0 < u := Real.rpow_pos_of_pos hp _
  have hh : u^3 = scaleCube (p i) (c i) := by
    simpa only [Nat.cast_ofNat] using! Real.rpow_inv_natCast_pow hp.le (by decide : 3 ≠ 0)
  have he := hh.trans (cube hi.2.2.2.2.ne' hi.1)
  have hmax := max_le_iff.mp he.ge
  obtain ⟨hj,hl⟩ := max_le_iff.mp hmax.2
  have hd := (pow_le_pow_iff_left₀ (abs_nonneg _) hu.le (by decide : 3 ≠ 0)).mp hmax.1
  have hr := (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hu.le (by decide : 3 ≠ 0)).mp hj
  have hj' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  rw [Real.sq_sqrt (abs_nonneg _)] at hj'
  refine ⟨hi,hu,hs.le,hh,hd,hj',hl,?_,hb.le,hc.le,hf.le⟩
  by_contra! h
  have h₁ := pow_lt_pow_left₀ (hd.lt_of_ne h.1) (abs_nonneg _) (by decide : 3 ≠ 0)
  have h₂ := pow_lt_pow_left₀ (hr.lt_of_ne (by
    intro hu'
    apply h.2.1
    change _ = u^2
    rw [← hu',Real.sq_sqrt (abs_nonneg _)])) (Real.sqrt_nonneg _) (by decide : 3 ≠ 0)
  exact he.not_gt (max_lt h₁ (max_lt h₂ (hl.lt_of_ne h.2.2)))

omit e
namespace Lane

structure Small (q : Data) (u : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1/2
  d : |q.d| ≤ u
  j : |q.j| ≤ u^2
  h : |q.h| ≤ u^3
  B : |q.B| ≤ 3
  C : |q.C| ≤ 2
  f : |q.f| ≤ 2

theorem of_scale {p : Params} {c u σ : ℝ} (h : Scale p c u) (hs : σ^2 = 1) :
    Small (coeff p c σ) u := by
  have ha : |σ| = 1 := by rcases sq_eq_one_iff.mp hs with e|e <;> simp [e]
  refine ⟨h.pos,h.small,?_,h.constant,?_,?_,h.pure,h.normal⟩ <;>
    simp only [coeff,abs_mul,abs_neg,ha,one_mul]
  · exact h.linear
  · exact h.shift
  exact h.cross

end Lane

end DH5.Line
end
