module

public import Solution.Leave

/-! ### Derivative and logarithmic derivative of the transfer from a graph -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open intervalIntegral Variation

def departure (F : Eqn) (j : ℝ → ℝ) (a : ℝ) := deriv j a - F a (j a)
def amplitude (g : ℝ → ℝ) (a b : ℝ) := Real.exp (∫ t in a..b, g t)
def distortion (g h : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, h t * amplitude g a t

structure Exit (X : QuadField) (Z : ChartMap) (a b : ℝ) (u g h : ℝ → ℝ)
    (F : Eqn) (j z : ℝ → ℝ) : Prop where
  route : Route X (fun s => Z s (j s)) (Z b) a z
  endpoint : z a = u b
  first : deriv z a = departure F j a * amplitude g a b
  second : bend z a = deriv (departure F j) a / departure F j a - g a +
    departure F j a * distortion g h a b

variable {U : Set Point} {X : QuadField} {F G H σ φ : Eqn} {a b : ℝ}
  {j z u : ℝ → ℝ} {Z : ChartMap}

theorem Visit.exit (hf : Frame X F σ Z U) (h : Visit F b a (u b) φ)
    (he : ∀ s ∈ uIcc b a, φ s (u b) = u s) (hz : Depart φ a (u b) j z)
    (hu : ∀ s ∈ uIcc b a, (s,u s) ∈ U)
    (hp : ∀ s ∈ uIcc b a, 0 < (b-a)*σ s (u s)) (hd : Partials F G H b a (u b) φ)
    (hg : ContinuousOn (fun s => G s (u s)) (uIcc b a))
    (hh : ContinuousOn (fun s => H s (u s)) (uIcc b a))
    (hj : DifferentiableAt ℝ (fun s => F s (j s)) a) (hn : departure F j a ≠ 0) :
    Exit X Z a b u (fun s => G s (u s)) (fun s => H s (u s)) F j z := by
  have h₁ : ContinuousOn (fun s => G s (φ s (u b))) (uIcc b a) :=
    hg.congr (fun t hi => by rw [he _ hi])
  have h₂ : ContinuousOn (fun s => H s (φ s (u b))) (uIcc b a) :=
    hh.congr (fun t hi => by rw [he _ hi])
  have hv := h.d_pos hd h₁ right_mem_uIcc
  have hv' := hz.first h
  change V φ a (u b) * deriv z a = departure F j a at hv'
  have hz' := right_ne_zero_of_mul (hv'.trans_ne hn)
  have heq (s) (hs : s ∈ uIcc b a) :
      V φ s (u b) = amplitude (fun t => G t (u t)) b s := by
    rw [h.d_eq hd h₁ hs,amplitude]
    exact congrArg _ (integral_congr fun t ht => by rw [he _ (uIcc_subset_uIcc_left hs ht)])
  refine ⟨hf.leave h hz (fun t hi => by rw [he _ hi]; exact hu _ hi)
    (fun t hi => by rw [he _ hi]; exact hp _ hi),hz.end_eq,?_,?_⟩
  · rw [← hv',amplitude,integral_symm,Real.exp_neg,← amplitude,← heq _ right_mem_uIcc]
    field_simp
  have h₃ : distortion (fun s => G s (u s)) (fun s => H s (u s)) a b * V φ a (u b) =
      -(V (V φ) a (u b) / V φ a (u b)) := by
    rw [h.dd_eq hd h₁ h₂,distortion,integral_symm,neg_mul,← integral_mul_const]
    congr 1
    apply integral_congr
    intro s hs
    dsimp only
    have hsub : uIcc a s ⊆ uIcc b a := by rw [uIcc_comm a]; exact uIcc_subset_uIcc_right hs
    rw [he _ hs,mul_assoc,heq _ right_mem_uIcc,amplitude,amplitude,← Real.exp_add,
      add_comm,integral_add_adjacent_intervals hg.intervalIntegrable
        (hg.mono hsub |>.intervalIntegrable)]
    rw [← amplitude,← heq _ hs,h.d_eq hd h₁ hs]
  have h₄ := hz.second h hd hj.hasDerivAt
  have h₅ : deriv (departure F j) a = dd j a - deriv (fun s => F s (j s)) a :=
    (hz.signal.dd.sub hj.hasDerivAt).deriv
  rw [he _ right_mem_uIcc] at h₄
  rw [bend,h₅,← hv']
  field_simp
  field_simp at h₃
  linarith only [h₄,congrArg (fun t => t*(deriv z a)^2) h₃]

theorem Trace.exit (hf : Frame X F σ Z U) (ho : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hu : Trace U F (min b a) (max b a) u)
    (hp : ∀ t ∈ uIcc b a, 0 < (b-a)*σ t (u t))
    (hg : ∀ t ∈ uIcc b a, ∀ᶠ z in 𝓝 (u t), HasDerivAt (F t) (G t z) z)
    (hh : ∀ t ∈ uIcc b a, HasDerivAt (G t) (H t (u t)) (u t))
    (hG : ContinuousOn (fun t => G t (u t)) (uIcc b a))
    (hH : ContinuousOn (fun t => H t (u t)) (uIcc b a))
    (hj : C2 j a) (he : u a = j a) (hn : departure F j a ≠ 0) :
    ∃ z, Exit X Z a b u (fun t => G t (u t)) (fun t => H t (u t)) F j z := by
  obtain ⟨φ,hφ,he'⟩ := hu.visit hf.opened ho
  have hd : Partials F G H b a (u b) φ :=
    ⟨fun t ht => by rw [he' _ ht]; exact hg _ ht,fun t ht => by rw [he' _ ht]; exact hh _ ht⟩
  have h₁ := hG.congr (g := fun t => G t (φ t (u b))) (fun t hi => by dsimp only; rw [he' _ hi])
  obtain ⟨z,hz⟩ := hφ.depart hj ((he' a right_mem_uIcc).trans he)
    (hφ.d_pos hd h₁ right_mem_uIcc).ne'
  have ha : (a,j a) ∈ U := he ▸ (hu a right_mem_uIcc).1
  have ht : DifferentiableAt ℝ (fun s => F s (j s)) a :=
    ((hf.opened.contDiffOn_iff.mp ho ha).differentiableAt (by simp)).comp a
      (f := fun s => (s,j s)) (differentiableAt_id.prodMk hj.d.differentiableAt)
  exact ⟨z,hφ.exit hf he' hz (fun _ hi => (hu _ hi).1) hp hd hG hH ht hn⟩

end DH5.Scalar
end
