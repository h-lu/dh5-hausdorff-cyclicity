module

public import Solution.Moving

/-! ### Transporting the two derivatives of a moving hitting time -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open Variation

structure Response (G H : ℝ → ℝ) (T : ℝ) (a b : ℝ) (u v : ℝ → ℝ) : Prop where
  speed : ∀ t ∈ Icc 0 T, HasDerivAt u (G t * u t) t
  slope : ∀ t ∈ Icc 0 T, HasDerivAt v (H t * u t) t
  last : u T = a
  final : v T = b

variable {T x w : ℝ} {φ F G H : Eqn} {τ : ℝ → ℝ}

theorem Visit.response (h : Visit F 0 T x φ) (ht : Arrive φ T x τ)
    (hp : Partials F G H 0 T x φ) (hT : 0 < T) (hn : F T (φ T x) ≠ 0)
    (hg : ContinuousOn (fun s => G s (φ s x)) (uIcc 0 T))
    (hs : HasDerivAt (fun t => F t (φ T x)) w T) :
    ∃ u v, Response (fun t => G t (φ t x)) (fun t => H t (φ t x)) T
        (F T (φ T x)) (G T (φ T x) - w/F T (φ T x)) u v ∧
      deriv τ x * u 0 = -1 ∧ dd τ x * (u 0)^2 = v 0 := by
  have hv (t) (hz : t ∈ uIcc 0 T) : 0 < V φ t x := h.d_pos hp hg hz
  have hV := (hv T right_mem_uIcc).ne'
  have h₁ := h.first ht
  have h₂ := h.second ht hp hs
  have hd : deriv τ x ≠ 0 := left_ne_zero_of_mul (h₁.trans_ne (neg_ne_zero.mpr hV))
  let u := fun s => -(V φ s x)/deriv τ x
  let v := fun s => dd τ x / (deriv τ x)^2 - V (V φ) s x/V φ s x/deriv τ x
  have hu : u 0 = -(1:ℝ)/deriv τ x := by unfold u; rw [h.d_start]
  have hv₀ : v 0 = dd τ x/(deriv τ x)^2 := by
    dsimp only [v]; rw [h.dd_start,zero_div,zero_div,sub_zero]
  refine ⟨u,v,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro t hi
    rw [← uIcc_of_le hT.le] at hi
    convert! (h.d_ode hp hi).neg.div_const (deriv τ x) using 1
    dsimp only [u]; ring
  · intro t hi
    rw [← uIcc_of_le hT.le] at hi
    have hv' := (hv _ hi).ne'
    have hr : HasDerivAt (fun s => V (V φ) s x/V φ s x) (H t (φ t x)*V φ t x) t := by
      convert! (h.dd_ode hp hi).div (h.d_ode hp hi) hv' using 1
      field_simp; ring
    convert! (hr.div_const (deriv τ x)).const_sub (dd τ x/(deriv τ x)^2) using 1
    dsimp only [u]; ring
  · dsimp only [u]
    rw [← h₁,mul_div_cancel_left₀ _ hd]
  · dsimp only [v]
    rw [show V φ T x = -(deriv τ x * F T (φ T x)) by linarith only [h₁]] at h₂ ⊢
    field_simp
    linarith only [h₂]
  · rw [hu]; field_simp
  · rw [hu,hv₀]; ring

end DH5.Scalar
end
