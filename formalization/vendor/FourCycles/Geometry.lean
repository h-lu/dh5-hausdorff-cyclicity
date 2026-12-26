module

public import FourCycles.Field
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Equilibria and rotation (Lemma 2.2)

The rotation of the linearization is definite at an equilibrium with nonreal
eigenvalues. Along a secant between distinct equilibria the two linearizations
have opposite velocities. This proves the count directly for *all* such
equilibria, whether or not they are surrounded by periodic orbits.
-/

namespace FourCycles

/-- The action of the Jacobian of a component on a vector. -/
def Poly.tangent (p : Poly) (z v : Plane) : ℝ := p.dx z * v.1 + p.dy z * v.2

/-- The numerator of the angular velocity of the linearization. -/
def Field.rotation (F : Field) (z v : Plane) : ℝ :=
  v.1 * F.Y.tangent z v - v.2 * F.X.tangent z v

theorem Poly.secant (p : Poly) (z w : Plane) :
    p.tangent z (z - w) + p.tangent w (z - w) = 2 * (p.eval z - p.eval w) := by
  simp only [Poly.tangent, Poly.dx, Poly.dy, Poly.eval, Prod.fst_sub, Prod.snd_sub]
  ring

theorem good_det {F : Field} {z : Plane} (hz : z ∈ F.good) : 0 < F.det z := by
  linarith only [hz.2, sq_nonneg (F.trace z)]

/-- Completing the square identifies the sign of rotation in every direction. -/
theorem good_rotation {F : Field} {z v : Plane} (hz : z ∈ F.good) (hv : v ≠ 0) :
    0 < F.Y.dx z * F.rotation z v := by
  have hd : 0 < 4 * F.det z - F.trace z ^ 2 := sub_pos.mpr hz.2
  have ha : F.Y.dx z ≠ 0 := by
    intro he
    simp only [Field.det, Field.trace, he, mul_zero, sub_zero] at hd
    nlinarith only [hd, sq_nonneg (F.Y.dy z - F.X.dx z)]
  have hid :
      4 * (F.Y.dx z * F.rotation z v) =
        (2 * F.Y.dx z * v.1 + (F.Y.dy z - F.X.dx z) * v.2) ^ 2 +
        (4 * F.det z - F.trace z ^ 2) * v.2 ^ 2 := by
    unfold Field.rotation Poly.tangent Field.det Field.trace
    ring
  by_cases hy : v.2 = 0
  · have hx : v.1 ≠ 0 := fun he => hv (Prod.ext he hy)
    have hs := sq_pos_of_ne_zero (mul_ne_zero ha hx)
    simp only [Field.rotation, Poly.tangent, hy, mul_zero, zero_mul, add_zero, sub_zero]
    nlinarith only [hs]
  · have hs := mul_pos hd (sq_pos_of_ne_zero hy)
    linarith only [hid, hs, sq_nonneg (2 * F.Y.dx z * v.1 + (F.Y.dy z - F.X.dx z) * v.2)]

private theorem equilibrium_secant {F : Field} {z w : Plane} (hz : F.eval z = 0)
    (hw : F.eval w = 0) :
    F.X.tangent z (z - w) + F.X.tangent w (z - w) = 0 ∧
    F.Y.tangent z (z - w) + F.Y.tangent w (z - w) = 0 := by
  have hx : F.X.eval z = F.X.eval w := congrArg Prod.fst (hz.trans hw.symm)
  have hy : F.Y.eval z = F.Y.eval w := congrArg Prod.snd (hz.trans hw.symm)
  simp only [Poly.secant, hx, hy, sub_self, mul_zero, and_self]

/-- Distinct candidate marks have opposite senses of rotation. -/
theorem good_opposite {F : Field} {z w : Plane} (hz : z ∈ F.good) (hw : w ∈ F.good)
    (hne : z ≠ w) : F.Y.dx z * F.Y.dx w < 0 := by
  have hv : z - w ≠ 0 := sub_ne_zero.mpr hne
  have hz' := good_rotation hz hv
  have hw' := good_rotation hw hv
  obtain ⟨hx, hy⟩ := equilibrium_secant hz.1 hw.1
  have hr : F.rotation w (z - w) = -F.rotation z (z - w) := by
    unfold Field.rotation
    rw [eq_neg_of_add_eq_zero_right hx, eq_neg_of_add_eq_zero_right hy]
    ring
  rw [hr, mul_neg, neg_pos] at hw'
  rcases mul_pos_iff.mp hz' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact mul_neg_of_pos_of_neg ha (neg_of_mul_neg_left hw' hb.le)
  · exact mul_neg_of_neg_of_pos ha (pos_of_mul_neg_left hw' hb.le)

theorem good_two (F : Field) : F.good.encard ≤ 2 := by
  classical
  let f : Plane → Bool := fun z => decide (0 < F.Y.dx z)
  have hi : Set.InjOn f F.good := by
    intro z hz w hw he
    by_contra hne
    rcases mul_neg_iff.mp (good_opposite hz hw hne) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [f, ha, not_lt.mpr hb.le] at he
    · simp [f, not_lt.mpr ha.le, hb] at he
  calc
    F.good.encard ≤ (Set.univ : Set Bool).encard :=
      Set.encard_le_encard_of_injOn (fun _ _ => Set.mem_univ _) hi
    _ = 2 := by simp [Set.encard_pair]

/-- The midpoint determinant vanishes between two distinct equilibria. -/
theorem equilibrium_midpoint {F : Field} {z w : Plane} (hz : F.eval z = 0)
    (hw : F.eval w = 0) (hne : z ≠ w) : F.det ((z + w) / 2) = 0 := by
  let m := (z + w) / 2
  let v := z - w
  have hm (p : Poly) : 2 * p.tangent m v = p.tangent z v + p.tangent w v := by
    dsimp [Poly.tangent, Poly.dx, Poly.dy, m]
    ring
  obtain ⟨hx, hy⟩ := equilibrium_secant hz hw
  have hX : F.X.tangent m v = 0 := by
    change F.X.tangent z v + F.X.tangent w v = 0 at hx
    linarith only [hx, hm F.X]
  have hY : F.Y.tangent m v = 0 := by
    change F.Y.tangent z v + F.Y.tangent w v = 0 at hy
    linarith only [hy, hm F.Y]
  have hx' : F.det m * v.1 = 0 := by
    calc
      _ = F.X.tangent m v * F.Y.dy m - F.Y.tangent m v * F.X.dy m := by
        unfold Field.det Poly.tangent
        ring
      _ = 0 := by rw [hX, hY, zero_mul, zero_mul, sub_self]
  have hy' : F.det m * v.2 = 0 := by
    calc
      _ = F.Y.tangent m v * F.X.dx m - F.X.tangent m v * F.Y.dx m := by
        unfold Field.det Poly.tangent
        ring
      _ = 0 := by rw [hX, hY, zero_mul, zero_mul, sub_self]
  by_contra hd
  exact sub_ne_zero.mpr hne (Prod.ext ((mul_eq_zero.mp hx').resolve_left hd)
    ((mul_eq_zero.mp hy').resolve_left hd))

/-- The identity of Lemma 2.2, with half the separation as its argument. -/
theorem equilibrium_H {F : Field} {z w : Plane} (hz : F.eval z = 0)
    (hw : F.eval w = 0) (hne : z ≠ w) :
    2 * F.H ((z - w) / 2) = F.det z + F.det w := by
  have hid : 2 * F.H ((z - w) / 2) + 2 * F.det ((z + w) / 2) = F.det z + F.det w := by
    dsimp [Field.H, Field.det, Field.quad, Poly.quad, Poly.dx, Poly.dy]
    ring
  simpa only [equilibrium_midpoint hz hw hne, mul_zero, add_zero] using hid

theorem good_H_pos {F : Field} {z w : Plane} (hz : z ∈ F.good) (hw : w ∈ F.good)
    (hne : z ≠ w) : 0 < F.H ((z - w) / 2) := by
  linarith only [equilibrium_H hz.1 hw.1 hne, good_det hz, good_det hw]

theorem good_one (F : Field) (h : ∀ v, F.H v ≤ 0) : F.good.encard ≤ 1 := by
  apply Set.encard_le_one_iff.mpr
  intro z w hz hw
  by_contra hne
  exact (not_lt.mpr (h _)) (good_H_pos hz hw hne)

end FourCycles
