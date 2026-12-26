module

public import Solution.CoreFrame

/-! ### First and logarithmic second variations on closed arcs -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

open intervalIntegral
def primitive (g : ℝ → ℝ) (x y t : ℝ) :=
  ∫ r in x..t, g (clampIcc (min x y) (max x y) min_le_max r)

theorem primitive_d {g : ℝ → ℝ} {x y : ℝ} (hg : ContinuousOn g (uIcc x y)) (t : ℝ)
    (ht : t ∈ uIcc x y) : HasDerivAt (primitive g x y) (g t) t := by
  let k := fun r => g (clampIcc (min x y) (max x y) min_le_max r)
  have hc : Continuous k :=
    (continuousOn_iff_continuous_domRestrict.mp hg).comp (continuous_clampIcc _ _ _)
  have hd := integral_hasDerivAt_right (hc.intervalIntegrable x t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  exact (show k t = g t by dsimp [k]; rw [clampIcc_of_mem _ ht]) ▸ hd

theorem primitive_eq {g : ℝ → ℝ} {x y t : ℝ} (ht : t ∈ uIcc x y) :
    primitive g x y t = ∫ r in x..t, g r :=
  integral_congr fun _ h => by rw [clampIcc_of_mem _ (uIcc_subset_uIcc_left ht h)]

structure Arc (s : Data) (z : ℝ → ℝ) (x y : ℝ) : Prop where
  span : x < y
  positive : ∀ t ∈ Icc x y, 0 < z t
  speed : ∀ t ∈ Icc x y, 0 < V s t (z t)
  ode : ∀ t ∈ Icc x y, HasDerivAt z (F s t (z t)) t
  convex : ∀ t ∈ Icc x y, ∀ r ∈ Icc x y, z t + F s t (z t)*(r-t) ≤ z r

structure Jet (s : Data) (z : ℝ → ℝ) (x y : ℝ) (j m : ℝ → ℝ) : Prop extends Arc s z x y where
  start : j x = 1
  init : m x = 0
  pos : ∀ t ∈ Icc x y, 0 < j t
  dj : ∀ t ∈ Icc x y, HasDerivAt j (G s t (z t)*j t) t
  dm : ∀ t ∈ Icc x y, HasDerivAt m (G₂ s t (z t)*j t) t

variable {p : Params} {c x y : ℝ} {Γ : Orbit}

theorem arc (hr : x < y) (ha : ∀ t ∈ Icc x y, At p c Γ t) :
    Arc (data p c) (graph p c Γ) x y :=
  ⟨hr,fun _ h => (ha _ h).pos,fun _ h => (ha _ h).speed,fun _ h => (ha _ h).ode,
    fun _ h _ h' => (ha _ h).tangent (ha _ h')⟩

theorem jets (hr : x < y) (ha : ∀ t ∈ Icc x y, At p c Γ t) :
    ∃ j m, Jet (data p c) (graph p c Γ) x y j m ∧
      j y = deriv (out p c x y) (graph p c Γ x) ∧ m y = bend (out p c x y) (graph p c Γ x) := by
  have h := effect hr ha
  let g := fun t => G (data p c) t (graph p c Γ t)
  let j := fun t => Real.exp (primitive g x y t)
  let d := fun t => G₂ (data p c) t (graph p c Γ t)*j t
  have hc : ContinuousOn j (uIcc x y) := fun t ht =>
    (primitive_d h.cont t ht).exp.continuousAt.continuousWithinAt
  have hd : ContinuousOn d (uIcc x y) := h.cont₂.mul hc
  refine ⟨j,primitive d x y,⟨arc hr ha,by simp [j,primitive],by simp [primitive],
    fun _ _ => Real.exp_pos _,?_,?_⟩,?_,?_⟩
  · rw [← uIcc_of_le hr.le]
    intro t ht
    rw [mul_comm]
    exact (primitive_d h.cont t ht).exp
  · rw [← uIcc_of_le hr.le]
    exact primitive_d hd
  · rw [h.first]
    exact congrArg Real.exp (primitive_eq right_mem_uIcc)
  rw [h.second,primitive_eq right_mem_uIcc]
  apply integral_congr
  intro t ht
  dsimp only [d,j]
  rw [primitive_eq ht]

end DH5.Line.Core
end
