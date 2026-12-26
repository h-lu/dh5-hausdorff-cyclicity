module

public import Solution.LineEnergy

/-! ### Nondegenerate scales and limiting fields in the projected chart -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Line

structure Limits (p : ℕ → Params) (c : ℕ → ℝ) : Prop where
  root : Tendsto c atTop (𝓝 0)
  slope : Tendsto (fun i => D (p i) (c i)) atTop (𝓝 1)
  base : Tendsto (fun i => S (p i) (c i)) atTop (𝓝 1)
  height : Tendsto (fun i => h (p i) (c i)) atTop (𝓝 0)
  quad : Tendsto (fun i => A (p i) (c i)) atTop (𝓝 0)
  cross : Tendsto (fun i => B (p i) (c i)) atTop (𝓝 2)
  pure : Tendsto (fun i => C (p i) (c i)) atTop (𝓝 (-1))
  linear : Tendsto (fun i => d (p i) (c i)) atTop (𝓝 0)
  const : Tendsto (fun i => j (p i) (c i)) atTop (𝓝 0)
  normal : Tendsto (fun i => f (p i) (c i)) atTop (𝓝 1)

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ}

theorem limits (hs : Sequence p Γ 1) (hc : Tendsto c atTop (𝓝 0)) : Limits p c := by
  have hD := hs.lim_D (Or.inr rfl) hc
  rw [add_zero] at hD
  have he := hs.norm.2.1.pow 2
  obtain ⟨_,h₂,hδ⟩ := hs.limit (Or.inr rfl)
  have hM : Tendsto (fun i => M (p i) (c i)) atTop (𝓝 1) := by
    simpa [M] using! (he.mul (hc.pow 2)).const_add 1
  have hE : Tendsto (fun i => E (p i) (c i)) atTop (𝓝 1) := by
    simpa [E] using! (h₂.const_add 1).add (hδ.mul hc)
  have hS : Tendsto (fun i => S (p i) (c i)) atTop (𝓝 1) := by
    simpa [S] using! hM.div hD one_ne_zero
  have hh : Tendsto (fun i => h (p i) (c i)) atTop (𝓝 0) := by
    simpa [h,L] using! ((hE.mul hM).sub (((he.mul hc).const_add 1).mul hD)).div hD one_ne_zero
  have hA : Tendsto (fun i => A (p i) (c i)) atTop (𝓝 0) := by
    simpa [A,P] using! (hc.sub (hδ.mul (hc.pow 2))).div hD one_ne_zero
  have hk := (tendsto_const_nhds (x := (1:ℝ))).sub hA
  have hq := h₂.add ((hδ.const_mul 3).mul hc)
  have hB : Tendsto (fun i => B (p i) (c i)) atTop (𝓝 2) := by
    simpa [B] using! hS.mul (((hk.const_mul 2).mul hE).sub hq)
  have hC : Tendsto (fun i => C (p i) (c i)) atTop (𝓝 (-1)) := by
    simpa [C] using! (hS.pow 2).mul
      (((hk.neg.mul (hE.pow 2)).add (hE.mul hq)).sub (hD.mul hδ))
  have hR : Tendsto (fun i => R (p i) (c i)) atTop (𝓝 (-1)) := by
    simpa [R] using! hS.mul (((hD.neg.mul he).add (((hE.const_mul 2).mul he).mul hc)).sub
      ((hE.pow 2).mul hS))
  refine ⟨hc,hD,hS,hh,hA,hB,hC,?_,?_,?_⟩
  · simpa [d] using! ((((hA.const_mul 2).mul hh).add_const 2).add hh).sub hB
  · simpa [j] using! ((((hA.mul (hh.pow 2)).add ((hh.const_add 2).mul hh)).sub
      (hB.mul hh)).add hC).sub hR
  convert ((hB.mul hh).sub (hC.const_mul 2)).add hR using 2
  congr 1; norm_num

structure Along (p : ℕ → Params) (Γ : ℕ → Orbit) (c : ℕ → ℝ) : Prop where
  seq : Sequence p Γ 1
  lim : Limits p c
  simple : ∀ᶠ i in atTop, GSimple (p i) (c i)

theorem along (hs : Sequence p Γ 1) : ∃ c, Along p Γ c := by
  obtain ⟨c,hc,he⟩ := hs.root_G
  exact ⟨c,hs,limits hs hc,he⟩

theorem Along.pos (hs : Along p Γ c) : ∀ᶠ i in atTop, 0 < scaleCube (p i) (c i) := by
  filter_upwards [hs.simple,hs.lim.cross.eventually_const_lt (by norm_num : (0:ℝ)<2)]
    with i hi hj
  exact cube_pos (hs.seq.orbit i) hi.2.2.2.2.ne' hi.1 hj

theorem Along.small (hs : Along p Γ c) : Tendsto (fun i => scaleCube (p i) (c i)) atTop (𝓝 0) := by
  have he := (hs.lim.linear.abs.pow 3).max
    ((hs.lim.const.abs.sqrt.pow 3).max hs.lim.height.abs)
  norm_num at he
  exact he.congr' (hs.simple.mono fun _ hi => (cube hi.2.2.2.2.ne' hi.1).symm)

end DH5.Line
end
