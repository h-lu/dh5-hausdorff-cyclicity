module

public import Solution.Interior

/-! ### Limiting coefficients at the two endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

/-- A sequence with a selected marked periodic orbit throughout. -/
structure Sequence (p : ℕ → Params) (C : ℕ → Orbit) (q : ℝ) : Prop where
  norm : normalized p
  orbit : ∀ n, marked (normalField (p n)) 0 (C n)
  coeff : Tendsto (fun n => (p n).a₁) atTop (𝓝 q)

namespace Sequence
open Chart
variable {p : ℕ → Params} {C : ℕ → Orbit} {q : ℝ} (h : Sequence p C q)
include h

theorem roots : (∀ᶠ n in atTop, finiteDirections (p n)) ∧
    ∀ ζ > 0, ∀ᶠ n in atTop, (p n).a₁ ∈ Ioo (-ζ) (1 + ζ) ∧ rootLocation (p n) ζ :=
  (projective_roots p h.norm fun n => ⟨_,h.orbit n⟩).2

theorem range : q ∈ Icc (0:ℝ) 1 := by
  have hv (ζ : ℝ) (hζ : 0 < ζ) : -ζ ≤ q ∧ q ≤ 1+ζ := by
    have he := h.roots.2 ζ hζ
    exact ⟨ge_of_tendsto h.coeff (he.mono fun _ hi => hi.1.1.le),
      le_of_tendsto h.coeff (he.mono fun _ hi => hi.1.2.le)⟩
  constructor
  · by_contra! hq
    linarith only [hq,(hv (-q/2) (by linarith only [hq])).1]
  by_contra! hq
  linarith only [hq,(hv ((q-1)/2) (by linarith only [hq])).2]

theorem endpoint (hu : ∀ n, 1 ≤ floquetMultiplier (normalField (p n)) (C n)) :
    q = 0 ∨ q = 1 := by
  rcases h.range.1.eq_or_lt with he|ha
  · exact Or.inl he.symm
  rcases h.range.2.eq_or_lt with he|hb
  · exact Or.inr he
  have ht := interior_attraction p C q h.norm h.orbit h.coeff ⟨ha,hb⟩
  exact False.elim (zero_lt_one.not_ge (ge_of_tendsto ht (Eventually.of_forall hu)))

theorem intercept (hq : q = 0 ∨ q = 1) : Tendsto (fun n => (p n).a₀) atTop (𝓝 0) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  obtain ⟨a,c,d,x,y,hf⟩ := select_family h.norm h.orbit h.coeff hl
  have ha : a = 0 := by
    rcases hq with rfl|rfl
    · simpa using hf.c_eq
    simpa using hf.d_eq.symm
  rw [← ha]; exact hf.a₀

theorem limit (hq : q = 0 ∨ q = 1) :
    Tendsto (fun n => (p n).a₀) atTop (𝓝 0) ∧
    Tendsto (fun n => (p n).a₂) atTop (𝓝 0) ∧
    Tendsto (fun n => (p n).δ) atTop (𝓝 0) := by
  have hd := h.norm.small.2.2.2.mul h.norm.2.1
  rw [mul_zero] at hd
  exact ⟨h.intercept hq,h.norm.small.2.2.1,
    hd.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (h.norm.1 i).ne')⟩

end Sequence
end DH5
end
