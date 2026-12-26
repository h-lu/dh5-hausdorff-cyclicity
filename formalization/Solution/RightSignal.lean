module

public import Solution.SlopeScale

/-! ### Transversality and the rate of departure at the right cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Finite

open Chart Scalar
open Upper (pack unpack Pack)

def rLaw (z : Pack × Pack × ℝ) (s : ℝ) :=
  z.2.2 + s*num (unpack z.1) s (z.2.2*s)/den (unpack z.2.1) s s

theorem ray_d (a s : ℝ) : deriv (ray a) s = a := by
  simpa only [mul_one] using! ((hasDerivAt_id' s).const_mul a).deriv

theorem ray_formula (p : Params) {a : ℝ} (ha : 0 < a) :
    departure (F p) (ray a) = rLaw (pack p,pack (scaled p a),a) := by
  funext s
  rw [departure,ray_d,ray,scale_F _ _ _ ha.ne',neg_div,sub_neg_eq_add]; rfl

theorem ray_lim : rLaw 0 1 = 1 ∧ deriv (rLaw 0) 1 = 1 := by
  have he : rLaw 0 =ᶠ[𝓝 1] id := by
    filter_upwards [eventually_ne_nhds one_ne_zero] with s hs
    simp [rLaw,unpack,den,num,P,m₁,M,G,hs]
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (hasDerivAt_id _).deriv⟩

theorem ray_smooth : ContDiffAt ℝ 2 (uncurry rLaw) (0,1) := by
  apply ContDiffAt.add (by fun_prop)
  apply ContDiffAt.div
  · simp only [num,m₁,P,unpack]; fun_prop
  · simp only [den,M,G,unpack]; fun_prop
  norm_num [den,M,G,unpack]

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ}

namespace Right
variable (h : Right p C b)
include h

theorem slope_lim : Tendsto (slope ∘ b) atTop (𝓝 1) := by
  simpa [slope,Function.comp_def] using! (h.limit.inv₀ (by norm_num)).neg

theorem height : Tendsto (fun i => level (C i) (b i)) atTop (𝓝 0) :=
  Upper.height_limit h.seq h.limit

theorem pos (i : ℕ) : 0 < level (C i) (b i) := Upper.pos (h.seq.orbit i).2 _

theorem scaled : Tendsto (fun i => pack (Finite.scaled (p i) (level (C i) (b i)))) atTop (𝓝 0) := by
  apply scaled_limit (Upper.pack_limit h.seq)
  have hv : ∀ᶠ i in atTop, 0 < level (C i) (b i) ∧
      Bottom.size (p i) ≤ level (C i) (b i)^4 ∧ 1*level (C i) (b i) ≤ |level (C i) (b i)| := by
    filter_upwards [h.bounded] with i hi
    exact ⟨h.pos i,hi.2,by rw [one_mul]; exact le_abs_self _⟩
  simpa only [pow_one] using! scale_bound h.height one_pos hv (by decide : 1 ≤ (3:ℕ))

theorem signal :
    Tendsto (fun i => departure (F (p i)) (ray (level (C i) (b i))) (slope (b i))) atTop (𝓝 1) ∧
    Tendsto (fun i => deriv (departure (F (p i)) (ray (level (C i) (b i)))) (slope (b i)))
      atTop (𝓝 1) := by
  have hp := ((Upper.pack_limit h.seq).prodMk_nhds (h.scaled.prodMk_nhds h.height)).prodMk_nhds
    h.slope_lim
  have h₁ := ray_smooth.continuousAt.tendsto.comp hp
  have h₂ := (partial_smooth (n := 1) ray_smooth).continuousAt.tendsto.comp hp
  change Tendsto _ _ (𝓝 (rLaw 0 1)) at h₁
  change Tendsto _ _ (𝓝 (deriv (rLaw 0) 1)) at h₂
  rw [ray_lim.1] at h₁
  rw [ray_lim.2] at h₂
  simp_rw [ray_formula _ (h.pos _)]
  exact ⟨h₁,h₂⟩

end Right

end DH5.Finite
end
