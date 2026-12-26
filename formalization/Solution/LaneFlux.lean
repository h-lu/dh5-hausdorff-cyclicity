module

public import Solution.LaneBend

/-! ### Signed transversality at a central or right-hand section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Chart
variable {p : Params} {c t : ℝ} {Γ : Orbit} {A : ℝ → Point}

theorem projected_flux (ha : DifferentiableAt ℝ A t)
    {a b : ℝ} (hx : HasDerivAt (x p c ∘ A) a t) (hy : HasDerivAt (y p c ∘ A) b t) :
    D p c^2/M p c * flux (normalField p) A t = a*dy p c (A t)-b*dx p c (A t) := by
  have hd := ha.hasDerivAt
  have h₁ : HasDerivAt (fun s => (A s).1) (deriv A t).1 t := hd.fst
  have h₂ : HasDerivAt (fun s => (A s).2) (deriv A t).2 t := hd.snd
  have h₃ := h₂.sub (h₁.const_mul c)
  have h₄ : HasDerivAt (x p c ∘ A) (linear p c (deriv A t)).1 t :=
    ((h₁.const_mul (D p c)).add (h₃.const_mul (E p c))).sub_const _
  have h₅ : HasDerivAt (y p c ∘ A) (linear p c (deriv A t)).2 t :=
    ((h₃.const_mul (D p c)).div_const (M p c)).const_add _
  rw [flux,← det,hx.unique h₄,hy.unique h₅]; rfl

theorem Core.At.section_flux (e : Core.At p c Γ t) :
    Section (normalField p) Γ (Core.point p c t) (Core.graph p c Γ t) ∧
    flux (normalField p) (Core.point p c t) (Core.graph p c Γ t) < 0 := by
  let z := Core.graph p c Γ t
  have hs : ContDiffAt ℝ 2 (Core.point p c t) z := by unfold Core.point lift; fun_prop
  suffices hn : flux (normalField p) (Core.point p c t) z < 0 from
    ⟨⟨e.hit,hs,hn.ne⟩,hn⟩
  have hx : x p c ∘ Core.point p c t = fun _ => unit p c*t :=
    funext fun w => congrArg Prod.fst (project_lift e.scale.root.2.2.2.2.ne' (_,unit p c^2*w))
  have hy : y p c ∘ Core.point p c t = fun w => unit p c^2*w :=
    funext fun w => congrArg Prod.snd (project_lift e.scale.root.2.2.2.2.ne' (unit p c*t,_))
  have he := projected_flux (p := p) (c := c) (hs.differentiableAt (by norm_num))
    (show HasDerivAt (x p c ∘ Core.point p c t) 0 z by rw [hx]; exact hasDerivAt_const _ _)
    (show HasDerivAt (y p c ∘ Core.point p c t) (unit p c^2) z by
      rw [hy]; simpa using (hasDerivAt_id' z).const_mul (unit p c^2))
  have hp := e.scale.pos
  have hv := Core.vx e.scale (Core.point p c t z) (congrFun hx z)
  rw [show y p c (Core.point p c t z) = _ from congrFun hy z,mul_div_cancel_left₀ _
    (pow_pos hp 2).ne'] at hv
  apply neg_of_mul_neg_right _ (div_nonneg (sq_nonneg (D p c)) (M_pos p c).le)
  rw [he,hv,zero_mul,zero_sub]
  exact neg_lt_zero.mpr (mul_pos (pow_pos hp _) (mul_pos (pow_pos hp _) e.speed))

namespace Lane

def gate (p : Params) (c σ : ℝ) (j : ℝ → ℝ) (r : ℝ) := point p c σ r (j r)

theorem gate_flux (gs : GSimple p c) {j : ℝ → ℝ} (hj : ContDiffAt ℝ 3 j t)
    (hh : gate p c 1 j t ∈ Γ) (hi : 0 < Plane.initial (law (coeff p c 1)) j t) :
    Section (normalField p) Γ (gate p c 1 j) t ∧ 0 < flux (normalField p) (gate p c 1 j) t := by
  have hm : ContDiffAt ℝ 2 m t := (m_smooth.of_le (by simp)).contDiffAt
  have hj' := hj.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)
  have hs : ContDiffAt ℝ 2 (gate p c 1 j) t := by unfold gate point lift ρ; fun_prop
  suffices hn : 0 < flux (normalField p) (gate p c 1 j) t from ⟨⟨hh,hs,hn.ne'⟩,hn⟩
  have hx : x p c ∘ gate p c 1 j = Real.exp :=
    funext fun w => ((coordinates gs w (j w) 1).1.trans (one_mul _))
  have hy : y p c ∘ gate p c 1 j = ρ*j := funext fun w => (coordinates gs w (j w) 1).2
  have he := projected_flux (p := p) (c := c) (hs.differentiableAt (by norm_num))
    (show HasDerivAt (x p c ∘ gate p c 1 j) (Real.exp t) t by rw [hx]; exact Real.hasDerivAt_exp t)
    (show HasDerivAt (y p c ∘ gate p c 1 j) (l t*ρ t*j t+ρ t*deriv j t) t by
      rw [hy]; exact (ρ_d t).mul (C2.d hj'))
  apply pos_of_mul_pos_right _ (div_nonneg (sq_nonneg (D p c)) (M_pos p c).le)
  rw [he,gate,normal gs,one_mul]
  apply pos_of_mul_pos_right _ (sq_nonneg (v t))
  have hw := height p c 1 t
  rw [neg_one_mul] at hw
  convert (mul_pos (ρp t) hi) using 1
  change _ = ρ t * (-V (coeff p c 1) t (j t)*deriv j t - W (coeff p c 1) t (j t))
  rw [W,← horiz gs (by norm_num : (1:ℝ)^2=1)]
  linear_combination (v t*Real.exp t*ρ t*j t+ρ t*j t+v t*h p c)*ev t + hw

end Lane

end DH5.Line
end
