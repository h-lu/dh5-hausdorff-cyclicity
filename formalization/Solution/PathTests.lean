module

public import Solution.PathDecay
public import Solution.RotationNeighborhood

/-! ### The strict line defects exclude analytic sequences of nonattracting orbits -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {p : ℕ → Params} {C : ℕ → Orbit} {r t : ℕ → ℝ}

theorem height_bound (e : Sequence p C 1) (hr : Tendsto r atTop (𝓝 0))
    (hg : ∀ᶠ i in atTop, G (p i) (r i) = 0 ∧ D (p i) (r i) ≠ 0 ∧
      h (p i) (r i) < 0 ∧ 0 < scaleCube (p i) (r i))
    (ht : Tendsto (fun i => (p i).ε*Real.log (|h (p i) (r i)|/scaleCube (p i) (r i)))
      atTop atBot) :
    ∀ᶠ i in atTop, |h (p i) (r i)| ≤ 1*Real.exp (-Real.pi/(p i).ε) := by
  have he := Line.limits e hr
  have hm := (he.linear.abs.pow 3).max ((he.const.abs.sqrt.pow 3).max he.height.abs)
  norm_num at hm
  filter_upwards [hg,ht.eventually (eventually_le_atBot (-Real.pi)),
    hm.eventually_lt_const one_pos] with i hi hj hk
  rw [one_mul]
  refine (le_div_self (abs_nonneg _) hi.2.2.2 ?_).trans ?_
  · rw [Line.cube hi.2.1 hi.1]; exact hk.le
  rw [← Real.log_le_iff_le_exp (div_pos (abs_pos.mpr hi.2.2.1.ne) hi.2.2.2),le_div_iff₀'
    (e.norm.1 i)]
  exact hj

theorem impossible {q : ℝ} (e : Sequence p C q) (hh : Line.High p C)
    (ht : Tendsto t atTop (𝓝[≠] 0)) (hp : Coeff t (model p))
    (hs : Tendsto (fun i => (p i).ε*Real.log |t i|) atTop (𝓝 0)) : False := by
  have hc := model_close e (e.endpoint hh)
  have he : Tendsto (fun i => (p i).ε) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨e.norm.2.1,Eventually.of_forall e.norm.1⟩
  rcases (line_tests p C q e.norm e.coeff fun i => ⟨e.orbit i,hh i⟩).1 with
      ⟨rfl,r,_,K,hK,hg⟩|⟨rfl,r,hr,hg,hl⟩
  · let g := fun i => G (p i) (r i)
    have h₁ : (model p).L (seq r) = 0 := by
      rw [model_L]; exact seq_eq (hg.mono fun _ hi => hi.2.1)
    have hu : seq g ∈ fieldOf t := hp.at_zero hc h₁
    have h₂ : seq g ≠ 0 := seq_ne (hg.mono fun _ hi => abs_pos.mp hi.2.2.2.2.2.1)
    exact h₂ (algebraic_flat ht hu (powers ht he hs hK (hg.mono fun _ hi => hi.2.2.2.2.2.2)))
  have h₁ : (model p).G (seq r) = 0 := seq_eq (hg.mono fun _ hi => hi.1)
  have hu := hp.at_one hc h₁
  rw [model_h] at hu
  have h₂ : seq (fun i => h (p i) (r i)) ≠ 0 := seq_ne (hg.mono fun _ hi => hi.2.2.2.2.2.1.ne)
  apply h₂ (algebraic_flat ht hu (powers ht he hs one_pos (height_bound e hr ?_ hl)))
  exact hg.mono fun _ hi => ⟨hi.1,hi.2.2.2.2.1,hi.2.2.2.2.2⟩

end DH5.Pathway
end
