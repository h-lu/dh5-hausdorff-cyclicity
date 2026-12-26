module

public import Solution.RampDrift

/-! ### A uniform exponential envelope with an integrable error in the rate -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def decay (μ x t : ℝ) := Real.exp (-μ*(t-x))

theorem decay_d (μ x t : ℝ) : HasDerivAt (decay μ x) (-μ * decay μ x t) t := by
  convert! (((hasDerivAt_id' t).sub_const x).const_mul (-μ)).exp using 1
  dsimp [decay]; ring

theorem decay_le {μ x t : ℝ} (hm : 0 ≤ μ) (ht : x ≤ t) : decay μ x t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) (sub_nonneg.mpr ht))

theorem envelope {x y K μ D P E : ℝ} {u : ℝ → ℝ} (hxy : x ≤ y) (hk : 0 ≤ K)
    (hm : 0 < μ) (hd : 0 ≤ D) (hp : 0 ≤ P) (he : 0 ≤ E) (hx : |u x| ≤ D)
    (hs : ∀ t ∈ Icc x y, ∃ α r, HasDerivAt u (α*u t + r) t ∧
      α ≤ -μ + K*Real.exp t ∧ |r| ≤ P*Real.exp t+μ*E) :
    |u y| ≤ (D*decay μ x y+P*Real.exp y+E)*Real.exp (K*Real.exp y) := by
  let v := fun t => D*decay μ x t+P*Real.exp t+E
  let g := fun t => K*Real.exp t
  have hg (t) : 1 ≤ Real.exp (g t) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hk (Real.exp_pos _).le)
  refine shield (g := g) (v := fun t => v t*Real.exp (g t)) hxy ?_ ?_
  · refine hx.trans (le_trans ?_ (le_mul_of_one_le_right (a := v x) (by unfold v decay; positivity) (hg x)))
    simp only [v,decay,sub_self,mul_zero,Real.exp_zero,mul_one]
    exact (le_add_of_nonneg_right (mul_nonneg hp (Real.exp_pos _).le)).trans
      (le_add_of_nonneg_right he)
  intro t ht
  obtain ⟨α,r,hu,hα,hr⟩ := hs t ht
  have h₁ : HasDerivAt g (g t) t := (Real.hasDerivAt_exp t).const_mul K
  have h₂ := (((decay_d μ x t).const_mul D).add ((Real.hasDerivAt_exp t).const_mul P)).add_const E
  refine ⟨α,r,_,_,hu,h₂.mul h₁.exp,h₁,hα.trans (by dsimp [g]; linarith only [hm]),?_⟩
  have h₃ : α*(v t*Real.exp (g t)) ≤ (-μ+g t)*(v t*Real.exp (g t)) :=
    mul_le_mul_of_nonneg_right hα (by unfold v decay; positivity)
  have h₄ := hr.trans (le_mul_of_one_le_right (by positivity) (hg t))
  simp only [Pi.add_apply]
  unfold v at *
  linarith only [h₃,h₄,show 0 ≤ μ*(P*Real.exp t)*Real.exp (g t) by positivity]

end DH5.Three
end
