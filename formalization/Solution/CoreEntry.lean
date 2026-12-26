module

public import Solution.Core

/-! ### First arrival and a pair of abscissas outside every bounded scaled interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

namespace Lane.Passage
variable {p : Params} {c K σ : ℝ} {Γ : Orbit} {z : Point} {d : Shot}
    (e : Passage p c σ K Γ z d)
include e

theorem last_speed : 0 ≤ V (coeff p c σ) (d.r d.T) (d.w d.T) := by
  have hd := (e.flight.dr (right_mem_Icc.mpr e.arc.duration.le)).neg
  rw [neg_neg] at hd
  exact left_sign hd e.arc.duration (fun t ht => neg_le_neg (e.arc.earlier _ ht).le)

theorem floor (h₁ : Core.At p c Γ (σ*K)) :
    Core.graph p c Γ (σ*K) = d.Z/unit p c^2 := by
  let w := point p c σ (d.r d.T) (d.w d.T)
  have hw : w ∈ Γ := e.arc.orbit _ (right_mem_Icc.mpr e.arc.duration.le)
  have h₀ := coordinates e.scale.root (d.r d.T) (d.w d.T) σ
  have hx : x p c w = unit p c*(σ*K) := by rw [show x p c w = _ from h₀.1,e.finish]; ring
  have hv : 0 ≤ dx p c w := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (vp (d.r d.T)))
    rw [show v (d.r d.T)^2*dx p c w = _ from horiz e.scale.root e.sign _ _]
    exact e.last_speed
  have h₂ := cross e.scale.root e.mark hw (by rw [hx]; exact h₁.span) hv
  have h₃ := bottom_eq e.scale.root e.mark hw h₂
  rw [hx] at h₃
  rw [Core.graph,h₃]
  exact congrArg (· / unit p c^2) h₀.2

end Lane.Passage

namespace Along
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} (e : Along p Γ c)
include e

theorem arms :
    ∃ δ > 0, ∀ᶠ i in atTop, ∃ u ∈ Γ i, -1 > x (p i) (c i) u ∧
      ∃ v ∈ Γ i, δ ≤ x (p i) (c i) v ∧ y (p i) (c i) v ≤ (2/δ)*x (p i) (c i) v := by
  obtain ⟨δ,hδ,hz⟩ := e.zones (le_refl 4)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hz,e.lim.height.eventually_lt_const hδ,
    (e.far (le_refl 4)).eventually (eventually_ge_atTop 2)] with i hi hh hf
  refine ⟨_,Sky.hit hi.root (e.seq.orbit i) 4,?_,_,Sky.hit hi.root (e.seq.orbit i) (-4),?_⟩
  · change x _ _ (edge _ _ _ _) < _
    linarith only [hf]
  change δ ≤ x _ _ (edge _ _ _ _) ∧ y _ _ (edge _ _ _ _) ≤ _*x _ _ (edge _ _ _ _)
  rw [(edge_eq hi.root (-4)).1,(edge_eq hi.root (-4)).2]
  refine ⟨by linarith only [hi.initial,hh,hδ],?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  linarith only [hi.initial,hh,hδ,
    mul_le_mul_of_nonneg_right hi.small (Real.exp_pos (Sky.graph (p i) (c i) (Γ i) (-4))).le]

theorem central (K : ℝ) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (-K) K, Core.At (p i) (c i) (Γ i) t := by
  obtain ⟨δ,hδ,hz⟩ := e.arms
  have hh := e.shrink.mul_const K
  rw [zero_mul] at hh
  filter_upwards [e.scales,hz,hh.eventually_lt_const one_pos,hh.eventually_lt_const hδ]
    with i hi h₁ h₂ h₃
  obtain ⟨u,hu,hu',v,hv,hv',_⟩ := h₁
  intro t ht
  refine ⟨hi,e.seq.orbit i,⟨u,hu,?_⟩,v,hv,?_⟩
  · linarith only [hu',h₂,mul_le_mul_of_nonneg_left ht.1 hi.pos.le]
  exact (mul_le_mul_of_nonneg_left ht.2 hi.pos.le).trans_lt (h₃.trans_le hv')

theorem core (t : ℝ) : ∀ᶠ i in atTop, Core.At (p i) (c i) (Γ i) t :=
  (e.central |t|).mono fun _ hi => hi t (abs_le.mp le_rfl)

end Along

end DH5.Line
end
