module

public import Solution.Integrand

/-! ### Uniform asymptotic of the numerator at infinite slope -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

theorem scaled_Z {p : Params} {s : ℝ} (hp : 0 < p.ε) (hs : s ≠ 0) (α : ℝ) :
    Z p α s / s = -α +
      (p.a₁*s⁻¹ + 2*p.a₂ - (3+α)*p.ε^2*p.a₀) * (M p s)⁻¹ +
      (((3+α)*(p.δ/p.ε^2) - (2+α)*p.a₁)*s⁻¹ - (1+α)*p.a₂) * (1-(M p s)⁻¹) := by
  have hm := M_pos p s
  unfold Z gp P G
  field_simp
  unfold M
  ring

variable {ι : Type*} {l : Ultrafilter ι} {p : ι → Params} {C : ι → Orbit} {q a : ℝ}
  {c d : ι → ℝ} {x y : ℝ} {α s u : ι → ℝ} {b : ℝ}

theorem lim_inv_s (hs : Tendsto (fun i => |s i|) l atTop) :
    Tendsto (fun i => (s i)⁻¹) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa [Function.comp_def] using! tendsto_inv_atTop_zero.comp hs

theorem lim_scaled_Z (h : Coeff l p q a) (hα : Tendsto α l (𝓝 b))
    (hs : Tendsto (fun i => |s i|) l atTop) :
    Tendsto (fun i => Z (p i) (α i) (s i) / s i) l (𝓝 (-b)) := by
  obtain ⟨z,hz⟩ := finite_limit (l := l) (f := fun i => (M (p i) (s i))⁻¹) (K := 1)
    (Eventually.of_forall fun i => by
      rw [abs_of_pos (inv_pos.mpr (M_pos _ _))]
      exact inv_le_one_of_one_le₀ (M_ge _ _))
  obtain ⟨k,hk⟩ := h.scale
  have hi := lim_inv_s hs
  have h₁ := ((h.a₁.mul hi).add (h.a₂.const_mul 2)).sub
    (((hα.const_add 3).mul (h.eps.pow 2)).mul h.a₀)
  have h₂ := ((((hα.const_add 3).mul hk).sub ((hα.const_add 2).mul h.a₁)).mul hi).sub
    ((hα.const_add 1).mul h.a₂)
  have hh := (hα.neg.add (h₁.mul hz)).add (h₂.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hz))
  simp only [mul_zero,zero_mul,add_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at hh
  apply hh.congr'
  filter_upwards [hs.eventually (eventually_gt_atTop 0), h.pos] with i hi hp
  exact (scaled_Z hp (abs_pos.mp hi) (α i)).symm

theorem Family.down (h : Family l p C q a c d x y) :
    Tendsto (fun i => rad (C i) 0 (0,-1)) l (𝓝 1) := by
  apply tendsto_sum_zero (tendsto_const_nhds (x := (1:ℝ)))
  apply abs_bound_zero h.slack
  filter_upwards [h.reg] with i hi
  exact le_add_of_nonneg_left (rad_nonneg hi.orbit.2 _)

end DH5.Chart
end
