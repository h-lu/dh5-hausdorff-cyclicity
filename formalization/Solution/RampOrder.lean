module

public import Solution.RampTilt

/-! ### Two-sided estimates for the signed distance between launches -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law.RampBox

variable {L : Law} {J : Cuts} {j δ M z y : ℝ} {q : Param} {u v : ℝ → ℝ}
    (h : L.RampBox J j δ M)
include h

theorem initial (hq : L.Ready j δ M q) (hh : |u y-root j q.1| ≤ L.h/4) :
    j*(L.ray j-u y) ∈ Icc (L.h/2) (2*L.h) := by
  have hd := (root_dist j q.1).trans hq.root
  rw [L.ray_eq h.sign]
  rcases h.sign with rfl|rfl <;>
    constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,
      (abs_le.mp hh).1,(abs_le.mp hh).2,h.basic.height]

theorem separate (hq : L.Ready j δ M q) (hu : L.RampPath j q z J.Z u)
    (hv : L.RampPath j q y J.Z v) (hy : z ≤ y) (hh : |u y-root j q.1| ≤ L.h/4) :
    let dist := j*(L.land J q j y-L.land J q j z)
    L.h/4*decay (2*L.rate j*q.2.1) y J.Z ≤ dist ∧
      dist ≤ 4*L.h*decay (L.rate j/2*q.2.1) y J.Z := by
  let A := 2*L.rate j*q.2.1
  let B := L.rate j/2*q.2.1
  let g := fun t => -A*t-M*Real.exp t
  let f := fun t => -B*t+M*Real.exp t
  let w := fun t => j*(v t-u t)
  have hw : w y ∈ Icc (L.h/2) (2*L.h) := by
    dsimp [w]; rw [hv.init]; exact h.initial hq hh
  have hp := h.toRampArea.pos
  have h₀ := h.basic.height
  have hg : w y * Real.exp (g J.Z-g y) ≤ w J.Z ∧ w J.Z ≤ w y * Real.exp (f J.Z-f y) := by
    apply growth hv.start ((half_pos h₀).le.trans hw.1)
    intro t ht
    have ht' := Icc_subset_Icc_left hy ht
    obtain ⟨α,hα,ha⟩ := h.toRampArea.secant h.sign hq.near hq.pos
      ((Real.exp_le_exp.mpr ht.2).trans h.chart) ((hu.inside _ ht').trans h.room)
      ((hv.inside _ ht).trans h.room)
    have hd := (Real.hasDerivAt_exp t).const_mul M
    refine ⟨α,_,_,?_,((hasDerivAt_id' t).const_mul (-A)).sub hd,
      ((hasDerivAt_id' t).const_mul (-B)).add hd,?_,?_⟩
    · convert! ((hv.ode ht).sub (hu.ode ht')).const_mul j using 1
      change α*(j*(v t-u t)) = _
      rw [ha]
      ring
    · unfold A; linarith only [hα.1]
    unfold B; linarith only [hα.2]
  dsimp only [land]
  rw [hu.path.exit,hv.path.exit]
  constructor
  · refine le_trans ?_ hg.1
    have hh' : decay A y J.Z ≤ 2*Real.exp (g J.Z-g y) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h.upper (Real.exp_pos _).le)
      rw [decay,← Real.exp_add,Real.exp_le_exp]
      unfold g
      linarith only [mul_pos hp (Real.exp_pos y)]
    linarith only [mul_le_mul_of_nonneg_left hh' h₀.le,
      mul_le_mul_of_nonneg_right hw.1 (Real.exp_pos (g J.Z-g y)).le]
  refine hg.2.trans ?_
  have hh' : Real.exp (f J.Z-f y) ≤ 2*decay B y J.Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.upper (Real.exp_pos _).le)
    rw [decay,← Real.exp_add,Real.exp_le_exp]
    unfold f
    linarith only [mul_pos hp (Real.exp_pos y)]
  linarith only [mul_le_mul_of_nonneg_left hh' h₀.le,
    mul_le_mul_of_nonneg_right hw.2 (Real.exp_pos (f J.Z-f y)).le]

end DH5.Three.Law.RampBox
end
