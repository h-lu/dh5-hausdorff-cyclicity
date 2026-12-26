module

public import Statement
public import FourCycles.ChordRotation
public import I41.Common.Defs
public import Mathlib.Topology.Maps.Proper.Basic

/-!
### Supporting lines of a periodic orbit

At two different maxima of a linear projection the vector field would have
the same tangential sign, by angular monotonicity. The normal velocity on
the common supporting line is a nonzero quadratic. At two distinct zeros
its slopes have opposite signs, which is incompatible with two maxima.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace FourCycles
variable {F : Field}

namespace Frame

variable (B : Frame) (L : Loop F)

theorem height_accel {t : ℝ} (ht : B.y (F.eval (L.z t)) = 0) :
    deriv (deriv (fun s => B.y (L.z s))) t =
      B.x (F.eval (L.z t)) * F.rotation (L.z t) B.v := by
  let p := L.z t
  let g := B.y ∘ F.eval
  have hg : Differentiable ℝ g := by
    unfold g Function.comp y wedge Field.eval Poly.eval
    fun_prop
  have hu : deriv (fun s => B.y (L.z s)) = g ∘ L.z :=
    funext fun s => (B.y_deriv L s).deriv
  have hv : F.eval p = B.x (F.eval p) • B.v := by
    conv => lhs; rw [← B.point_xy (F.eval p), show B.y (F.eval p) = 0 from ht]
    ext <;> simp [point]
  let r := fun s : ℝ => p + s • B.v
  have hr : HasDerivAt r B.v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const B.v).const_add p
  have hr0 : r 0 = p := by simp [r]
  have hd := (hg (r 0)).hasFDerivAt.comp_hasDerivAt 0 hr
  rw [hr0] at hd
  have eq : g ∘ r = fun s : ℝ => g p + F.rotation p B.v * s + F.T B.v * s^2 := by
    funext s
    have hxy : B.x (r s) = B.x p + s := by
      rw [x_ray, show B.x B.v = 1 from B.det, mul_one]
    have hy : B.y (r s) = B.y p := by rw [y_ray]; simp [y, wedge, mul_comm]
    simpa only [hxy, add_sub_cancel_left] using! B.normal_eq F hy
  rw [eq] at hd
  have hs := hasDerivAt_id' (0 : ℝ)
  have h' : fderiv ℝ g p B.v = F.rotation p B.v := by
    simpa using hd.unique (((hs.const_mul (F.rotation p B.v)).const_add (g p)).add
      ((hs.pow 2).const_mul (F.T B.v)))
  rw [hu, ((hg _).hasFDerivAt.comp_hasDerivAt t (L.ode t)).deriv]
  change fderiv ℝ g p (F.eval p) = _
  conv => lhs; rw [hv, map_smul, h', smul_eq_mul]

theorem height_max {t : ℝ} (ht : ∀ s, B.y (L.z s) ≤ B.y (L.z t)) :
    B.y (F.eval (L.z t)) = 0 ∧ B.x (F.eval (L.z t)) * F.rotation (L.z t) B.v ≤ 0 := by
  have hm : IsLocalMax (fun s => B.y (L.z s)) t := Eventually.of_forall ht
  have hz := hm.hasDerivAt_eq_zero (B.y_deriv L t)
  refine ⟨hz, ?_⟩
  rw [← B.height_accel L hz]
  by_contra! h
  have hn := Peaks.at_min (B.y_deriv L t).continuousAt.neg hm.neg (by simpa using h.ne')
  exact h.not_ge (by simpa using hn.le)

/-- The sign factor of the angular inequality is the same at every maximum. -/
theorem max_tangent {m : Plane} (hm : Surrounds (range L.z) m) (he : F.eval m = 0)
    {t : ℝ} (ht : ∀ s, B.y (L.z s) ≤ B.y (L.z t)) :
    F.Y.dx m * B.x (F.eval (L.z t)) < 0 := by
  obtain ⟨A, hA⟩ := radial_frame F
  have hp := A.chords_angular hA L hm he
    (z := L.z t) ⟨t,t,rfl,rfl,le_rfl,le_rfl⟩ (fun h => hm.1 ⟨t,h⟩)
  obtain ⟨s, hs⟩ := (B.surrounds_level hm).2
  have h := sub_pos.mpr (hs.trans_le (ht s))
  rw [Field.angular, B.wedge_eq, (B.height_max L ht).1, mul_zero, zero_sub, B.y_sub] at hp
  exact neg_of_mul_neg_left (b := B.y (L.z t) - B.y m)
    (by linarith only [hp]) h.le

theorem max_unique {s t : ℝ} (hs : ∀ r, B.y (L.z r) ≤ B.y (L.z s))
    (ht : ∀ r, B.y (L.z r) ≤ B.y (L.z t)) : L.z s = L.z t := by
  have hy := le_antisymm (ht s) (hs t)
  by_contra hn
  have hx : B.x (L.z s) ≠ B.x (L.z t) := fun h => hn (B.point_eq h hy)
  obtain ⟨hs0, hss⟩ := B.height_max L hs
  obtain ⟨ht0, htt⟩ := B.height_max L ht
  have h₁ : F.rotation (L.z t) B.v + F.T B.v * (B.x (L.z s) - B.x (L.z t)) = 0 := by
    apply (mul_eq_zero.mp (show (_ + _) * (B.x (L.z s) - B.x (L.z t)) = 0 from
      by linarith only [B.normal_eq F hy, hs0, ht0])).resolve_right (sub_ne_zero.mpr hx)
  have h₂ : F.rotation (L.z s) B.v + F.T B.v * (B.x (L.z t) - B.x (L.z s)) = 0 := by
    apply (mul_eq_zero.mp (show (_ + _) * (B.x (L.z t) - B.x (L.z s)) = 0 from
      by linarith only [B.normal_eq F hy.symm, hs0, ht0])).resolve_right (sub_ne_zero.mpr hx.symm)
  have hrot : F.rotation (L.z s) B.v = -F.rotation (L.z t) B.v := by
    linarith only [h₁,h₂]
  have hne : F.rotation (L.z t) B.v ≠ 0 := by
    intro h
    have hc := (mul_eq_zero.mp (show F.T B.v * (B.x (L.z s) - B.x (L.z t)) = 0 by
      linarith only [h₁,h])).resolve_right (sub_ne_zero.mpr hx)
    apply B.not_invariant L t
    intro a
    rw [B.normal_eq F (B.y_point _ _), ht0, h, hc]
    ring
  obtain ⟨m, he, hm⟩ := L.encloses
  have hsign := mul_pos_of_neg_of_neg (B.max_tangent L hm he hs) (B.max_tangent L hm he ht)
  rw [mul_mul_mul_comm] at hsign
  have hp := pos_of_mul_pos_right hsign (mul_self_nonneg _)
  rw [hrot, mul_neg, neg_nonpos] at hss
  have hf := mul_nonpos_of_nonneg_of_nonpos hss htt
  rw [mul_mul_mul_comm] at hf
  exact hf.not_gt (mul_pos hp (mul_self_pos.mpr hne))
end Frame
end FourCycles
end
