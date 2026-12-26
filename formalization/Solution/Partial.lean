module

public import Solution.Transit
public import Solution.BottomUniform

/-! ### Uniform estimates on derivatives in auxiliary coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def part (f : E → ℝ → F) (p : E) := deriv (f p)

theorem partial_smooth {f : E → ℝ → F} {p : E} {t : ℝ} {n : ℕ}
    (h : ContDiffAt ℝ (n+1 : ℕ) (uncurry f) (p,t)) :
    ContDiffAt ℝ n (uncurry (part f)) (p,t) := by
  have h' := h.fderiv_right (m := n) (by simp)
  apply (h'.clm_apply (contDiffAt_const (c := ((0:E),(1:ℝ))))).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with z hz
  have hd := (hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))
  exact hd.deriv

theorem on_slice {n : WithTop ℕ∞} {f : E → ℝ → F} {p : E} {t : ℝ}
    (h : ContDiffAt ℝ n (uncurry f) (p,t)) : ContDiffAt ℝ n (f p) t :=
  h.comp t (show ContDiffAt ℝ n (fun s => (p,s)) t by fun_prop)

theorem small_difference {ι : Type*} {l : Filter ι} {u v : ι → E} {a : E}
    {f : E → ℝ} {b w : ι → ℝ}
    (h : ContDiffAt ℝ 1 f a) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a))
    (hb : Tendsto b l (𝓝 0)) (hp : ∀ᶠ i in l, 0 ≤ b i ∧ 0 ≤ w i)
    (hd : ∀ᶠ i in l, dist (u i) (v i) ≤ (b i)^2*w i) :
    ∀ᶠ i in l, |f (u i)-f (v i)| ≤ b i*w i := by
  obtain ⟨K,S,hS,hK⟩ := h.exists_lipschitzOnWith
  have ht := hb.const_mul (K:ℝ)
  rw [mul_zero] at ht
  filter_upwards [hu hS,hv hS,ht.eventually_lt_const one_pos,hp,hd] with i hi hj hk h₁ h₂
  rw [← Real.dist_eq]
  apply (hK.dist_le_mul _ hi _ hj).trans
  apply le_trans (mul_le_mul_of_nonneg_left h₂ K.coe_nonneg)
  linarith only [mul_le_mul_of_nonneg_right hk.le (mul_nonneg h₁.1 h₁.2)]

theorem small_product {ι : Type*} {l : Filter ι} {b w c v : ι → ℝ} {d : ℝ}
    (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 d))
    (hp : ∀ᶠ i in l, 0 ≤ b i ∧ 0 ≤ w i)
    (hd : ∀ᶠ i in l, |v i| ≤ (b i)^2*w i) :
    ∀ᶠ i in l, |c i*v i| ≤ b i*w i := by
  have ht := hc.abs.mul hb
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const one_pos,hp,hd] with i hk h₁ h₂
  rw [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (abs_nonneg (c i)))
  linarith only [mul_le_mul_of_nonneg_right hk.le (mul_nonneg h₁.1 h₁.2)]

theorem along_choices {ι κ : Type*} {l : Filter ι} {P Q : ι → κ → Prop}
    (h : ∀ u : Ultrafilter (ι × κ), Tendsto (@Prod.fst ι κ) u l →
      (∀ᶠ z : ι × κ in u, P z.1 z.2) → ∀ᶠ z : ι × κ in u, Q z.1 z.2) :
    ∀ᶠ i in l, ∀ k, P i k → Q i k := by
  apply (choices_iff (Q := uncurry Q)).mp
  apply all_ultra
  intro u hu
  exact h u (choices_fst.mono_left hu) (choices_prop.filter_mono hu)

end DH5
end
