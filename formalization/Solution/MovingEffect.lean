module

public import Solution.SaddleLimit

/-! ### A moving exit on a scalar graph and both derivatives of its hitting time -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open Variation intervalIntegral

structure Hit (X : QuadField) (Z : ChartMap) (a b : ℝ) (u J g h : ℝ → ℝ)
    (L B : ℝ) (τ : ℝ → ℝ) : Prop where
  route : Route X (Z a) (fun t => Z t (J t)) (u a) τ
  endpoint : τ (u a) = b
  first : deriv τ (u a) * L = -amplitude g a b
  second : bend τ (u a) = distortion g h a b + B*deriv τ (u a)

variable {U : Set Point} {X : QuadField} {F G H σ φ : Eqn} {a b x w : ℝ}
    {Z : ChartMap} {u g h : ℝ → ℝ}

theorem moving_effect (hf : Frame X F σ Z U)
    (ho : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hu : Trace U F (min a b) (max a b) u)
    (hp : ∀ t ∈ uIcc a b, 0 < (b-a)*σ t (u t))
    (hg : ∀ t ∈ uIcc a b, ∀ᶠ z in 𝓝 (u t), HasDerivAt (F t) (G t z) z)
    (hh : ∀ t ∈ uIcc a b, HasDerivAt (G t) (H t (u t)) (u t))
    (hd : HasDerivAt (fun t => F t (u b)) w b) (hle : F b (u b) ≠ 0) :
    ∃ τ, Hit X Z a b u (fun _ => u b)
      (fun t => G t (u t)) (fun t => H t (u t)) (F b (u b))
      (G b (u b)-w/F b (u b)) τ := by
  have he := effects hf ho hu hp hg hh
  obtain ⟨φ,hφ,hz⟩ := hu.visit hf.opened ho
  have hm := hz b right_mem_uIcc
  obtain ⟨τ,ht⟩ := hφ.arrive (by rwa [hm])
  have hv := hf.moving hφ ht (fun t h => by rw [hz t h]; exact (hu t h).1)
    (fun t h => by rw [hz t h]; exact hp _ h)
  have h₁ : Partials F G H a b (u a) φ := by
    constructor <;> intro t h <;> rw [hz t h]
    · exact hg t h
    exact hh t h
  have hc : ContinuousOn (fun t => G t (φ t (u a))) (uIcc a b) :=
    he.cont.congr (fun t h => by rw [hz t h])
  have hc' : ContinuousOn (fun t => H t (φ t (u a))) (uIcc a b) :=
    he.cont₂.congr (fun t h => by rw [hz t h])
  have h₂ := hφ.first ht
  have h₃ := hφ.second ht h₁ (w := w) (by rwa [hm])
  rw [hm] at hv h₂ h₃
  have hp' := hφ.d_pos h₁ hc right_mem_uIcc
  have hn := left_ne_zero_of_mul (h₂.trans_ne (neg_ne_zero.mpr hp'.ne'))
  refine ⟨τ,hv,ht.2.1,?_,?_⟩
  · rw [h₂,hφ.d_eq h₁ hc right_mem_uIcc,amplitude]
    congr 2
    exact integral_congr fun t hi => by rw [hz t hi]
  have hj : V (V φ) b (u a)/V φ b (u a) = distortion
      (fun t => G t (u t)) (fun t => H t (u t)) a b := by
    rw [hφ.dd_eq h₁ hc hc',distortion]
    apply integral_congr
    intro t hi
    dsimp only
    rw [hz t hi,amplitude]
    congr 2
    exact integral_congr fun r hr => by rw [hz r (uIcc_subset_uIcc_left hi hr)]
  rw [bend,← hj]
  field_simp
  linear_combination V φ b (u a) * h₃ +
    (-G b (u b)*deriv τ (u a)*V φ b (u a) - V (V φ) b (u a)) * h₂

end DH5.Scalar
end
