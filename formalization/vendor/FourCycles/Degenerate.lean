module

public import FourCycles.Disk
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Degenerate infinity (the auxiliary proof for forward-bounded fields)

If the homogeneous part is radial, every periodic orbit belongs to a
family. Here we vary a concrete periodic solution by a projective dilation
about its mark. This avoids any choice of argument or time change.
-/

namespace FourCycles

noncomputable section

open Set Filter
open scoped Topology

def Field.radialRate (F : Field) (v : Plane) : ℝ := F.X.xx * v.1 + F.Y.yy * v.2

/-- An identically zero angular cubic gives a linear radial factor. -/
theorem radial_quad {F : Field} (h : ∀ z, F.T z = 0) (v : Plane) :
    F.quad.eval v = F.radialRate v • v := by
  have ha := h (1, 0)
  have hb := h (0, 1)
  have hc := h (1, 1)
  have hd := h (1, -1)
  norm_num [Field.T, Field.quad, Poly.eval, Poly.quad] at ha hb hc hd
  have hx : F.X.xy = F.Y.yy := by linarith
  have hy : F.Y.xy = F.X.xx := by linarith
  apply Prod.ext <;>
    simp [Field.eval, Field.quad, Poly.eval, Poly.quad, Field.radialRate, ha, hb, hx, hy] <;> ring

theorem Poly.expansion (p : Poly) (a v : Plane) (r : ℝ) :
    p.eval (a + r • v) = p.eval a + r * p.tangent a v + r^2 * p.quad.eval v := by
  dsimp [Poly.eval, Poly.tangent, Poly.dx, Poly.dy, Poly.quad]
  ring

namespace Projective

variable {F : Field} {a : Plane}

/-- A covector pulled back through the invertible linearization at the mark.
Its value on `v` is represented by `wedge b v`. -/
def b (F : Field) (a : Plane) : Plane :=
  ((F.Y.yy * F.X.dx a - F.X.xx * F.X.dy a) / F.det a,
   (F.Y.yy * F.Y.dx a - F.X.xx * F.Y.dy a) / F.det a)

theorem dual (ha : a ∈ F.good) (v : Plane) :
    wedge (b F a) (F.X.tangent a v, F.Y.tangent a v) = F.radialRate v := by
  have hd := (good_det ha).ne'
  dsimp [wedge, b, Poly.tangent, Field.radialRate]
  field_simp
  unfold Field.det
  ring

theorem expansion (h : ∀ z, F.T z = 0) (ha : a ∈ F.good) (v : Plane) (r : ℝ) :
    F.eval (a + r • v) = r • (F.X.tangent a v, F.Y.tangent a v) +
      (r^2 * F.radialRate v) • v := by
  have hx : F.X.eval a = 0 := congrArg Prod.fst ha.1
  have hy : F.Y.eval a = 0 := congrArg Prod.snd ha.1
  have hx' : F.X.quad.eval v = F.radialRate v * v.1 := congrArg Prod.fst (radial_quad h v)
  have hy' : F.Y.quad.eval v = F.radialRate v * v.2 := congrArg Prod.snd (radial_quad h v)
  apply Prod.ext <;> simp [Field.eval, Poly.expansion, hx, hy, hx', hy', mul_assoc]

theorem radial_velocity (h : ∀ z, F.T z = 0) (ha : a ∈ F.good) (z : Plane) :
    wedge (b F a) (F.eval z) = F.radialRate (z - a) * (1 + wedge (b F a) (z - a)) := by
  have he := expansion h ha (z - a) 1
  simp only [one_smul, one_pow, one_mul, add_sub_cancel] at he
  rw [he, ← dual ha (z - a)]
  dsimp [wedge]
  ring

def denominator (a b : Plane) (ε : ℝ) (z : Plane) : ℝ := 1 - ε * wedge b (z - a)
def factor (a b : Plane) (ε : ℝ) (z : Plane) : ℝ := (1 + ε) / denominator a b ε z
def dilation (a b : Plane) (ε : ℝ) (z : Plane) : Plane := a + factor a b ε z • (z - a)

@[simp] theorem dilation_zero (a b z : Plane) : dilation a b 0 z = z := by
  simp [dilation, factor, denominator]

/-- The transformed parametrization solves the original equation. -/
theorem dilation_ode (h : ∀ z, F.T z = 0) (ha : a ∈ F.good) (L : Loop F) (ε : ℝ)
    (hd : ∀ s, denominator a (b F a) ε (L.z s) ≠ 0) :
    F.Solution (fun s => dilation a (b F a) ε (L.z s)) := by
  intro s
  let v := L.z s - a
  let e := F.radialRate v
  let r := factor a (b F a) ε (L.z s)
  have hv := (L.ode s).sub_const a
  have hw : HasDerivAt (fun t => wedge (b F a) (L.z t - a))
      (e * (1 + wedge (b F a) v)) s := by
    have hx : HasDerivAt (fun t => (L.z t - a).1) (F.eval (L.z s)).1 s := hv.fst
    have hy : HasDerivAt (fun t => (L.z t - a).2) (F.eval (L.z s)).2 s := hv.snd
    exact ((hy.const_mul _).sub (hx.const_mul _)).congr_deriv (radial_velocity h ha _)
  have hr : HasDerivAt (fun t => factor a (b F a) ε (L.z t)) (r * (r - 1) * e) s := by
    refine ((hasDerivAt_const s (1 + ε)).div ((hw.const_mul ε).const_sub 1) (hd s)).congr_deriv ?_
    have hn : 1 - ε * wedge (b F a) v ≠ 0 := hd s
    change (0 * (1 - ε * wedge (b F a) v) -
      (1 + ε) * -(ε * (e * (1 + wedge (b F a) v)))) / (1 - ε * wedge (b F a) v)^2 =
      (1 + ε) / (1 - ε * wedge (b F a) v) * ((1 + ε) / (1 - ε * wedge (b F a) v) - 1) * e
    field_simp
    ring
  refine ((hr.smul hv).const_add a).congr_deriv ?_
  have he := expansion h ha v 1
  have hz : a + (1 : ℝ) • v = L.z s := by simp [v]
  rw [hz, one_smul, one_pow, one_mul] at he
  change r • F.eval (L.z s) + (r * (r - 1) * e) • v = F.eval (a + r • v)
  rw [he, expansion h ha]
  apply Prod.ext <;> dsimp [e] <;> ring

theorem dilation_cont (a b z : Plane) :
    ContinuousAt (fun p : ℝ × Plane => dilation a b p.1 p.2) (0, z) := by
  unfold dilation factor denominator wedge
  fun_prop (disch := simp)

theorem dilation_small (L : Loop F) (a b : Plane) {U : Set Plane}
    (hu : IsOpen U) (he : range L.z ⊆ U) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ s, 0 < denominator a b ε (L.z s) ∧ dilation a b ε (L.z s) ∈ U) ∧
      ∃ s t, dilation a b ε (L.z s) ≠ dilation a b ε (L.z t) := by
  have hc : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ range L.z, 0 < denominator a b ε z ∧ dilation a b ε z ∈ U := by
    apply L.compact.eventually_forall_of_forall_eventually
    intro z hz
    have hd : Continuous (fun p : ℝ × Plane => denominator a b p.1 p.2) := by
      unfold denominator wedge
      fun_prop
    have hp : 0 < denominator a b 0 z := by simp [denominator]
    exact (continuousAt_const.eventually_lt hd.continuousAt hp).and
      ((dilation_cont a b z).eventually (hu.mem_nhds (by simpa using he hz)))
  obtain ⟨s, t, hst⟩ := L.moves
  have hk (z : Plane) : ContinuousAt (fun ε => dilation a b ε z) 0 :=
    (dilation_cont a b z).comp (f := fun ε => (ε, z)) (continuousAt_id.prodMk continuousAt_const)
  have hs : ∀ᶠ ε in 𝓝 (0 : ℝ), dilation a b ε (L.z s) ≠ dilation a b ε (L.z t) :=
    (((hk (L.z s)).sub (hk (L.z t))).eventually_ne (y := 0)
      (by simpa using sub_ne_zero.mpr hst)).mono fun _ h => sub_ne_zero.mp h
  filter_upwards [hc, hs] with ε he hst
  exact ⟨fun s => he _ (mem_range_self s), s, t, hst⟩

/-- Positive parameters strictly increase one support value of the orbit. -/
theorem dilation_moves (L : Loop F) {a : Plane} (ha : Surrounds (range L.z) a)
    (b : Plane) {ε : ℝ} (hε : 0 < ε) (hp : ∀ s, 0 < denominator a b ε (L.z s)) :
    range (fun s => dilation a b ε (L.z s)) ≠ range L.z := by
  obtain ⟨B, hB⟩ : ∃ B : Frame, b = 0 ∨ B.v = b := by
    by_cases h : b = 0
    · exact ⟨⟨(1, 0), (0, 1), by simp [wedge]⟩, Or.inl h⟩
    obtain ⟨B, he⟩ := Frame.exists_frame b h
    exact ⟨B, Or.inr he⟩
  obtain ⟨u, hu⟩ := (B.surrounds_level ha).2
  obtain ⟨s, hs⟩ := Frame.Loop_max L B.y B.y_cont
  have hh := hu.trans_le (hs u)
  have hn : 0 ≤ wedge b (L.z s - a) := by
    rcases hB with rfl | rfl
    · simp [wedge]
    · have he : wedge B.v (L.z s - a) = B.y (L.z s) - B.y a := by
        dsimp [Frame.y, wedge]
        ring
      rw [he]
      exact sub_nonneg.mpr hh.le
  have hg : 1 < factor a b ε (L.z s) := by
    rw [factor, lt_div_iff₀ (hp s), one_mul, denominator]
    linarith only [mul_nonneg hε.le hn, hε]
  have hgt : B.y (L.z s) < B.y (dilation a b ε (L.z s)) := by
    have he : B.y (dilation a b ε (L.z s)) = B.y (L.z s) +
        (factor a b ε (L.z s) - 1) * (B.y (L.z s) - B.y a) := by
      dsimp [dilation, Frame.y, wedge]
      ring
    rw [he]
    exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hg) (sub_pos.mpr hh))
  intro he
  obtain ⟨t, ht⟩ : dilation a b ε (L.z s) ∈ range L.z := he ▸ mem_range_self s
  exact hgt.not_ge ((congrArg B.y ht.symm).le.trans (hs t))

end Projective

/-- No isolated periodic orbits when the angular cubic vanishes identically. -/
theorem degenerate_no_cycles {F : Field} (h : ∀ z, F.T z = 0) : F.cycles = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro Γ ⟨⟨z, hz, hm, ⟨T, ht, hp⟩, rfl⟩, U, hu, he, hi⟩
  let L : Loop F := ⟨z, hz, hm, T, ht, hp⟩
  obtain ⟨a, ha, hs⟩ := L.encloses
  let b := Projective.b F a
  have hh := Projective.dilation_small L a b hu he
  obtain ⟨ε, hε, hd, hn⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  let z' := fun s => Projective.dilation a b ε (L.z s)
  have hz' : F.PeriodicOrbit (range z') :=
    ⟨z', Projective.dilation_ode h (enclosed_good hs ha) L ε (fun s => (hd s).1.ne'), hn,
      ⟨T, ht, fun s => congrArg (Projective.dilation a b ε) (hp s)⟩, rfl⟩
  exact Projective.dilation_moves L hs b hε (fun s => (hd s).1)
    (hi _ hz' (range_subset_iff.mpr fun s => (hd s).2))

theorem affine_no_cycles {F : Field} (h : ∀ z, F.quad.eval z = 0) : F.cycles = ∅ := by
  apply degenerate_no_cycles
  intro z
  change wedge z (F.quad.eval z) = 0
  simp [h, wedge]

end
end FourCycles
