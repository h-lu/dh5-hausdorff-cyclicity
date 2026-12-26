module

public import I41.PalomarDefinitions
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

/-! ## The unscaled field, marked orbits and the whole graphic -/
noncomputable section
open Filter Set Topology I41
namespace DH5

/-- Use the ordinary Mathlib instance under the same name in both modules.
This keeps Lean's module-local proof cache from renaming the witness for 2. -/
local instance numeralTwo : Nat.AtLeastTwo 2 := inferInstance

/-- A point of the entire affine plane. -/
abbrev Point := ℝ × ℝ

/-- An orbit is counted by its image, independently of parametrization. -/
abbrev Orbit := Set Point

/-- Euclidean ambient space for the upper unit hemisphere, with chord distance. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Both coefficient blocks have order 1, x, y, x², xy, y². -/
def base : QuadField := ⟨0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1⟩

/-- The distinguished equilibrium of the unperturbed field. -/
def m₀ : Point := (0, 1)

/-- Cartesian coordinates in Euclidean three-space. -/
def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

/-- Central projection from the affine chart of height one to the sphere. -/
def j (p : Point) : Space :=
  (Real.sqrt (1 + p.1^2 + p.2^2))⁻¹ • vec p.1 p.2 1

/-- Closure of the horizontal line together with the full upper equatorial semicircle. -/
def graphic : Set Space :=
  closure (j '' {p : Point | p.2 = 0}) ∪
    (fun t => vec (Real.cos t) (Real.sin t) 0) '' Icc 0 Real.pi

/-- Euclidean Hausdorff distance of each full compactified orbit from the graphic. -/
def gap (C : Orbit) : ℝ := Metric.hausdorffDist (j '' C) graphic

/-- Total first-return multiplicity within the open Hausdorff ball of radius ρ. -/
def mass (X : QuadField) (ρ : ℝ) : ℕ∞ :=
  cycleMultiplicityIn X (fun C => gap C < ρ)

/-- Cardinality of the set of distinct isolated periodic images in the same ball. -/
def count (X : QuadField) (ρ : ℝ) : ℕ∞ :=
  {C : Orbit | IsLimitCycle X C ∧ gap C < ρ}.encard

/-- Simultaneous uniform bounds for some pair of positive radii. -/
def bounds (measure : QuadField → ℝ → ℕ∞) : Set ℕ :=
  {N | ∃ η > 0, ∃ ρ > 0, ∀ X : QuadField, ‖X - base‖ < η → measure X ρ ≤ (N : ℕ∞)}

/-- Bounded complementary component, as in Alex Gerko's FourCycles.Surrounds (0BSD). -/
def inside (C : Orbit) (p : Point) : Prop :=
  p ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ p)

/-- Boundary and all bounded complementary components in the finite plane. -/
def disk (C : Orbit) : Set Point := C ∪ {p | inside C p}

/-- The point m is specified separately, including for normalized fields with m = 0. -/
def marked (X : QuadField) (m : Point) (C : Orbit) : Prop :=
  IsPeriodicOrbit X C ∧ inside C m

/-- Trace of the linearization in the standard ordered basis. -/
def tr (X : QuadField) (m : Point) : ℝ :=
  (fderiv ℝ X.eval m (1, 0)).1 + (fderiv ℝ X.eval m (0, 1)).2

/-- Determinant of the linearization in the same basis. -/
def jac (X : QuadField) (m : Point) : ℝ :=
  det2 (fderiv ℝ X.eval m (1, 0)) (fderiv ℝ X.eval m (0, 1))

/-- An equilibrium within Euclidean distance 1/4 of the original mark. -/
def localZero (X : QuadField) (m : Point) : Prop :=
  X.eval m = 0 ∧ m.1^2 + (m.2 - 1)^2 < 1/16

/-- The unique local equilibrium, with positive trace and determinant. -/
def source (X : QuadField) (m : Point) : Prop :=
  localZero X m ∧ (∀ z, localZero X z → z = m) ∧ 0 < tr X m ∧ 0 < jac X m

/-- Eigenvalues l(1 ± i ε), with either sign of the real part. -/
def spectrum (X : QuadField) (m : Point) (l ε : ℝ) : Prop :=
  X.eval m = 0 ∧ l ≠ 0 ∧ 0 < ε ∧ tr X m = 2*l ∧ jac X m = l^2*(1 + ε^2)

/-- Absolute imaginary-to-real spectral ratio on the asserted focus domain. -/
def ratio (X : QuadField) (m : Point) : ℝ :=
  Real.sqrt (4 * jac X m - (tr X m)^2) / |tr X m|

/-- Signs +1 and −1 specify counterclockwise and clockwise motion. -/
def sense (σ : ℝ) : Prop := σ = 1 ∨ σ = -1

/-- Strict angular motion of sign σ around m at p. -/
def turns (X : QuadField) (m : Point) (σ : ℝ) (p : Point) : Prop :=
  0 < σ * det2 (p - m) (X.eval p)

/-- Lemma 2.1 includes the angular sign throughout the punctured closed disk. -/
def PeriodicDisk : Prop :=
  ∀ (X : QuadField) (C : Orbit), IsPeriodicOrbit X C →
    IsCompact (disk C) ∧ StrictConvex ℝ (disk C) ∧ frontier (disk C) = C ∧
    interior (disk C) = {p | inside C p} ∧
    ∃ m, inside C m ∧ X.eval m = 0 ∧ (∀ z, inside C z → X.eval z = 0 → z = m) ∧
      (tr X m)^2 < 4 * jac X m ∧ ∃ σ, sense σ ∧
        ∀ p ∈ disk C, p ≠ m → turns X m σ p

/-- Corollary 3.2 has a single threshold for every focus, including sinks. -/
def SpectralBound : Prop :=
  ∃ ε₀ > 0, ∀ (X : QuadField) (m : Point) (l ε : ℝ), spectrum X m l ε → ε < ε₀ →
    cycleMultiplicityIn X (fun C => inside C m) ≤ 2

/-! ## Theorem A. The classification ranges over periodic images, including nonisolated ones. -/

/-- An isolated hyperbolic orbit of return order one. -/
def simple (X : QuadField) (C : Orbit) : Prop :=
  IsLimitCycle X C ∧ limitCycleMultiplicity X C = 1 ∧ IsHyperbolic X C

/-- An isolated orbit of exact first-return order two. -/
def doubleCycle (X : QuadField) (C : Orbit) : Prop :=
  IsLimitCycle X C ∧ limitCycleMultiplicity X C = 2

/-- C is the sole image with property S. -/
def sole (S : Orbit → Prop) (C : Orbit) : Prop := ∀ D, S D ↔ D = C

/-- Exactly the images C and D satisfy S. The attracting C lies inside the repelling D. -/
def pair (X : QuadField) (S : Orbit → Prop) (C D : Orbit) : Prop :=
  C ≠ D ∧ (∀ E, S E ↔ E = C ∨ E = D) ∧ (∀ p ∈ C, inside D p) ∧
  simple X C ∧ IsAttracting X C ∧ simple X D ∧ IsRepelling X D

/-- Radial coordinate s based at p, increasing outwards from m. -/
def sectionPoint (m p : Point) (s : ℝ) : Point := p + s • (p - m)

/-- Actual one-sided displacement, in a coordinate increasing away from m. -/
def oneSided (X : QuadField) (m : Point) (C : Orbit) : Prop :=
  ∀ p ∈ C, ∃ T P τ r, IsFirstReturnMap X C p (p - m) T P τ r ∧
    (∀ᶠ s in 𝓝[<] (0 : ℝ), inside C (sectionPoint m p s) ∧ s < P s ∧ P s < 0) ∧
    (∀ᶠ s in 𝓝[>] (0 : ℝ), sectionPoint m p s ∉ disk C ∧ s < P s)

/-- Precisely one orbit satisfies S and it is simple and attracting. -/
def single (X : QuadField) (S : Orbit → Prop) (C : Orbit) : Prop :=
  sole S C ∧ simple X C ∧ IsAttracting X C

/-- No marked orbit or a single attracting simple cycle. -/
def firstAlternative (X : QuadField) (m : Point) : Prop :=
  (∀ C, ¬ marked X m C) ∨ ∃ C, single X (marked X m) C

/-- Complete alternatives for all marked periodic images at one field. -/
def configuration (X : QuadField) (m : Point) : Prop :=
  firstAlternative X m ∨
  (∃ C, sole (marked X m) C ∧ doubleCycle X C ∧ oneSided X m C) ∨
  ∃ C D, pair X (marked X m) C D

/-- Two distinct marked cycles of a single field, both in the open graphic ball. -/
def closePair (X : QuadField) (m : Point) (ρ : ℝ) : Prop :=
  ∃ C D, pair X (marked X m) C D ∧ gap C < ρ ∧ gap D < ρ

/-- One fixed analytic germ with a single marked attractor for all small t > 0. -/
def analyticOne (Y : ℝ → QuadField) : Prop :=
  Y 0 = base ∧ AnalyticAt ℝ Y 0 ∧ ∀ ρ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
    ∃ m C, source (Y t) m ∧ single (Y t) (marked (Y t) m) C ∧ gap C < ρ

/-- Both sharp counts, the entire classification and both assertions on fixed germs. -/
def TheoremA : Prop :=
  IsLeast (bounds mass) 2 ∧ IsLeast (bounds count) 2 ∧
  (∃ η > 0, ∀ X : QuadField, ‖X - base‖ < η →
    ∃ m, source X m ∧ configuration X m) ∧
  (∀ η > 0, ∀ ρ > 0, ∃ X : QuadField, 0 < ‖X - base‖ ∧ ‖X - base‖ < η ∧
    ∃ m, source X m ∧ closePair X m ρ) ∧
  (∃ ρ > 0, ∀ Y : ℝ → QuadField, AnalyticAt ℝ Y 0 → Y 0 = base →
    ∃ δ > 0, ∀ t : ℝ, 0 < |t| → |t| < δ →
      mass (Y t) ρ ≤ 1 ∧ ∃ m, source (Y t) m ∧ firstAlternative (Y t) m) ∧
  ∃ Y, analyticOne Y

/-! ## Rotation in the original orthonormal axes -/

/-- Rotate each velocity, leaving its point of application fixed. -/
def rotate (X : QuadField) (θ : ℝ) : QuadField :=
  let u := fun a b : ℝ => Real.cos θ * a - Real.sin θ * b
  let v := fun a b : ℝ => Real.sin θ * a + Real.cos θ * b
  ⟨u X.p00 X.q00, u X.p10 X.q10, u X.p01 X.q01,
   u X.p20 X.q20, u X.p11 X.q11, u X.p02 X.q02,
   v X.p00 X.q00, v X.p10 X.q10, v X.p01 X.q01,
   v X.p20 X.q20, v X.p11 X.q11, v X.p02 X.q02⟩

/-- Marked periodic images of the selected sign at the field under consideration. -/
def oriented (X : QuadField) (m : Point) (σ : ℝ) (C : Orbit) : Prop :=
  marked X m C ∧ ∀ p ∈ C, turns X m σ p

/-- Every marked image at the initial field has this same sign. -/
def commonSense (X : QuadField) (m : Point) (σ : ℝ) : Prop :=
  sense σ ∧ ∀ C, marked X m C → oriented X m σ C

/-- No isolation of other periodic images, exact count or stability is assumed. -/
def hasPair (X : QuadField) (m : Point) : Prop :=
  ∃ C D, C ≠ D ∧ IsLimitCycle X C ∧ inside C m ∧ IsLimitCycle X D ∧ inside D m

/-- Two distinct marked limit cycles or a marked cycle of order two. -/
def initial (X : QuadField) (m : Point) : Prop :=
  hasPair X m ∨ ∃ C, doubleCycle X C ∧ inside C m

/-- Admissible fold f and break b within the common range of angles. -/
def angles (R f b : ℝ) : Prop := -R < f ∧ f ≤ 0 ∧ 0 < b ∧ b < R

/-- All angles in the range with two distinct marked images of the selected sign. -/
def coexistence (R : ℝ) (X : QuadField) (m : Point) (σ : ℝ) : Set ℝ :=
  {β ∈ Ioo (-R) R | ∃ C D, C ≠ D ∧ oriented (rotate X (σ*β)) m σ C ∧
                                    oriented (rotate X (σ*β)) m σ D}

/-- Width of the entire set of coexistence angles, never a chosen subinterval. -/
def width (R : ℝ) (X : QuadField) (m : Point) (w : ℝ) : Prop :=
  ∃ σ f b, commonSense X m σ ∧ angles R f b ∧
    coexistence R X m σ = Ioo f b ∧ w = b - f

/-- A true first hit near a fold, also for angles with no nearby fixed point. -/
def firstHit (X : QuadField) (m p : Point) (r s u t : ℝ) : Prop :=
  s ∈ Ioo (-r) r ∧ u ∈ Ioo (-r) r ∧ 0 < t ∧
  ∃ γ, IsIntegralCurveOn X γ (Icc 0 t) ∧ γ 0 = sectionPoint m p s ∧
    γ t = sectionPoint m p u ∧ ∀ v ∈ Ioo 0 t, γ v ∉ sectionPoint m p '' Ioo (-r) r

/-- Displacement from the identity in a fixed transverse coordinate. -/
def disp (P : ℝ → ℝ) (s : ℝ) : ℝ := P s - s

/-- The radial displacement has a strict quadratic minimum and decreases with signed angle. -/
def foldAt (Y : ℝ → QuadField) (m : Point) (f : ℝ) (C : Orbit) : Prop :=
  ∀ p ∈ C, ∃ (T r : ℝ) (P τ : ℝ → ℝ → ℝ),
    IsFirstReturnMap (Y f) C p (p - m) T (P f) (τ f) r ∧
    ContDiffAt ℝ 2 (Function.uncurry P) (f, 0) ∧
    ContDiffAt ℝ 2 (Function.uncurry τ) (f, 0) ∧
    (∀ᶠ z : ℝ × ℝ in 𝓝 (f, 0), firstHit (Y z.1) m p r z.2 (P z.1 z.2) (τ z.1 z.2)) ∧
    deriv (disp (P f)) 0 = 0 ∧ 0 < iteratedDeriv 2 (disp (P f)) 0 ∧
    deriv (fun β => disp (P β) 0) f < 0

/-- Unique positive ray parameter of intersection with the orbit. -/
def rayRadius (C : Orbit) (m v : Point) (r : ℝ) : Prop :=
  0 < r ∧ m + r • v ∈ C ∧ ∀ s > 0, m + s • v ∈ C → s = r

/-- Strict shrinkage and expansion on every ray for the same two branches. -/
def motion (m : Point) (f b : ℝ) (inner outer : ℝ → Orbit) : Prop :=
  ∀ v : Point, v ≠ 0 → ∃ r s : ℝ → ℝ,
    (∀ β ∈ Ioo f b, rayRadius (inner β) m v (r β) ∧ rayRadius (outer β) m v (s β) ∧
      r β < s β) ∧ StrictAntiOn r (Ioo f b) ∧ StrictMonoOn s (Ioo f b)

/-- Homogeneous velocity of degree two projected onto the tangent plane of the sphere. -/
def compactField (X : QuadField) (q : Space) : Space :=
  let h := fun a b c d e g : ℝ =>
    a*(q 2)^2 + b*q 0*q 2 + c*q 1*q 2 + d*(q 0)^2 + e*q 0*q 1 + g*(q 1)^2
  let u := h X.p00 X.p10 X.p01 X.p20 X.p11 X.p02
  let v := h X.q00 X.q10 X.q01 X.q20 X.q11 X.q02
  vec u v 0 - (q 0*u + q 1*v) • q

/-- Invariant Jordan curve of the compactified field containing a singularity. -/
def singularJordan (X : QuadField) (K : Set Space) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ (∀ q ∈ K, ‖q‖ = 1 ∧ 0 ≤ q 2) ∧
  (∃ g : Circle → Space, Continuous g ∧ Function.Injective g ∧ range g = K) ∧
  (∃ q ∈ K, compactField X q = 0) ∧
  ∀ q ∈ K, ∃ γ : ℝ → Space, γ 0 = q ∧
    ∀ t, γ t ∈ K ∧ HasDerivAt γ (compactField X (γ t)) t

/-- Nonemptiness and finiteness guard the real-valued Hausdorff metric.
Every point of the limiting graphic is singular. -/
def Localization : Prop :=
  singularJordan base graphic ∧ (∀ q ∈ graphic, compactField base q = 0) ∧
  (∀ (X : QuadField) (C : Orbit), IsPeriodicOrbit X C →
    (j '' C).Nonempty ∧ IsCompact (j '' C) ∧ Metric.hausdorffEDist (j '' C) graphic ≠ ⊤) ∧
  (∃ M : QuadField → Point, M base = m₀ ∧ AnalyticAt ℝ M base ∧
    ∀ᶠ X in 𝓝 base, source X (M X)) ∧
  (∀ ρ > 0, ∃ η > 0, ∀ X : QuadField, ‖X - base‖ < η →
    ∃ m, source X m ∧ ∀ C, marked X m C → gap C < ρ) ∧
  (∃ ρ₀ > 0, ∀ ρ ∈ Ioc (0 : ℝ) ρ₀, ∃ η > 0, ∀ X : QuadField, ‖X - base‖ < η →
    ∃ m, source X m ∧ ∀ C, IsPeriodicOrbit X C → (gap C < ρ ↔ inside C m))

/-- Hausdorff convergence of the compactified images along the indicated filter. -/
def approaches (family : ℝ → Orbit) (l : Filter ℝ) (K : Set Space) : Prop :=
  Tendsto (fun β => Metric.hausdorffDist (j '' family β) K) l (𝓝 0)

/-- One choice of fold and branches for all four columns, their motion and their limits. -/
def diagram (R : ℝ) (X : QuadField) (m : Point) (σ f b : ℝ) : Prop :=
  let Y := fun β => rotate X (σ*β)
  let S := fun β => oriented (Y β) m σ
  commonSense X m σ ∧ angles R f b ∧ coexistence R X m σ = Ioo f b ∧
  ∃ (F : Orbit) (inner outer : ℝ → Orbit) (K : Set Space),
    (∀ β ∈ Ioo (-R) f, ∀ C, ¬ S β C) ∧
    sole (S f) F ∧ doubleCycle (Y f) F ∧ oneSided (Y f) m F ∧ foldAt Y m f F ∧
    (∀ β ∈ Ioo f b, pair (Y β) (S β) (inner β) (outer β)) ∧
    (∀ β ∈ Ico b R, single (Y β) (S β) (inner β)) ∧
    motion m f b inner outer ∧
    approaches inner (𝓝[>] f) (j '' F) ∧ approaches outer (𝓝[>] f) (j '' F) ∧
    approaches inner (𝓝[<] b) (j '' inner b) ∧ approaches outer (𝓝[<] b) K ∧
    singularJordan (Y b) K ∧ (∃ q ∈ K, 0 < q 2) ∧ Disjoint (j '' inner b) K

/-- Punctured coefficient ball about the original quadratic field. -/
def near (X : QuadField) (η : ℝ) : Prop := 0 < ‖X - base‖ ∧ ‖X - base‖ < η

/-- Two quantifier directions for the limsup, with a sharp sequence of actual pairs. -/
def sharpLog (R : ℝ) : Prop :=
  (∀ ξ > 0, ∃ η > 0, ∀ X m w, near X η → localZero X m → initial X m → width R X m w →
    0 < ratio X m ∧ 0 < w ∧ ratio X m * Real.log w < -Real.pi + ξ) ∧
  (∀ ξ > 0, ∀ η > 0, ∃ X m w, near X η ∧ source X m ∧ hasPair X m ∧ width R X m w ∧
    0 < ratio X m ∧ 0 < w ∧ -Real.pi - ξ < ratio X m * Real.log w)

/-- The two one-sided exponential consequences, away from the threshold π. -/
def exponentialBounds (R : ℝ) : Prop :=
  (∀ k ∈ Ioo (0 : ℝ) Real.pi, ∃ η > 0, ∀ X m w, near X η → localZero X m →
    initial X m → width R X m w → w ≤ Real.exp (-k / ratio X m)) ∧
  (∀ k > Real.pi, ∀ η > 0, ∃ X m w, near X η ∧ source X m ∧ hasPair X m ∧
    width R X m w ∧ 0 < ratio X m ∧ Real.exp (-k / ratio X m) ≤ w)

/-- Uniform diagram for every eligible initial field and a unique width. -/
def rotationLaw (R η : ℝ) : Prop :=
  ∀ X : QuadField, ‖X - base‖ < η → ∃ m, source X m ∧
    (initial X m → spectrum X m (tr X m / 2) (ratio X m) ∧
      (∃ σ f b, diagram R X m σ f b) ∧ ∃! w, width R X m w)

/-- A marked limit cycle with multiplier at least one. -/
def nonattracting (X : QuadField) (m : Point) : Prop :=
  ∃ C, IsLimitCycle X C ∧ inside C m ∧ 1 ≤ floquetMultiplier X C

/-- The choices at different angles in this interval are independent. -/
def IntervalBound : Prop :=
  ∀ ξ > 0, ∃ η > 0, ∀ (X : QuadField) (m : Point) (I : Set ℝ),
    ‖X - base‖ < η → localZero X m → I.OrdConnected → I.Nonempty →
    (∀ β ∈ I, |β| < η) → sInf I < sSup I →
    (∀ β ∈ I, nonattracting (rotate X β) m) →
    let ratios := (fun β => ratio (rotate X β) m) '' I
    BddAbove ratios ∧ 0 < sSup ratios ∧
      sSup ratios * Real.log (sSup I - sInf I) < -Real.pi + ξ

/-- A single rotation range for the diagram, limsup and sharp exponential scale. -/
def TheoremB : Prop :=
  ∃ R > 0, ∃ η > 0, rotationLaw R η ∧ sharpLog R ∧ exponentialBounds R

/-! ## The three-root construction and the seven-parameter unfolding -/

/-- Section 9 in x = X/ε and y = 1 + Y, extended polynomially to ε = 0. -/
def exampleField (a b τ c ε : ℝ) : QuadField :=
  let δ := τ*ε^2
  let a₀ := -δ*a*b*c
  let a₁ := δ*(a*b + a*c + b*c)
  let a₂ := -δ*(a+b+c)
  ⟨(1-τ)*ε, 0, (2*τ-1)*ε, 0, 1, -τ*ε,
   a₂, (1-a₁)*ε, -1-2*a₂, a₀*ε^2, a₁*ε, 1+a₂⟩

/-- Separated slopes and the strict constraint on the saddle exponent in §9. -/
def exampleParameters (k a b τ : ℝ) : Prop :=
  let ν := (b-a)/(a*(1-b))
  0 < a ∧ a < b ∧ b < 1 ∧ 0 < τ ∧ τ < 1 ∧ ν < 1 ∧
    Real.pi / Real.sqrt (1-τ) / (1-ν) < k

/-- The closed angle band works for one field, including both endpoints.
The fold occurs on the rotation of this very field. -/
def exampleBand (R k ε η ρ : ℝ) (X : QuadField) : Prop :=
  let d := Real.exp (-k/ε)
  near X η ∧ source X m₀ ∧ spectrum X m₀ 1 ε ∧ ratio X m₀ = ε ∧
  (∀ β : ℝ, |β| ≤ d → closePair (rotate X β) m₀ ρ) ∧
  ∃ f b, diagram R X m₀ 1 f b ∧ f < -d ∧ d < b ∧ width R X m₀ (b-f) ∧ 2*d ≤ b-f ∧
    near (rotate X f) η ∧ source (rotate X f) m₀ ∧
    ∃ C, doubleCycle (rotate X f) C ∧ inside C m₀ ∧ gap C < ρ

/-- The same three-root family supplies an analytic path and tunable pairs. -/
def Attainment : Prop :=
  ∃ R > 0, ∃ η₀ > 0, rotationLaw R η₀ ∧ sharpLog R ∧ exponentialBounds R ∧
    ∀ k > Real.pi, ∃ (a b τ c₁ : ℝ) (c : ℝ → ℝ),
      exampleParameters k a b τ ∧ b < c₁ ∧ c₁ < 1 ∧ analyticOne (exampleField a b τ c₁) ∧
      Tendsto c (𝓝[>] 0) (𝓝 1) ∧
      let Y := fun ε => exampleField a b τ (c ε) ε
      Tendsto Y (𝓝[>] 0) (𝓝 base) ∧ ¬ AnalyticAt ℝ Y 0 ∧
        ∀ η > 0, ∀ ρ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < c ε ∧ exampleBand R k ε η ρ (Y ε)

/-- The seven free coefficients of the Dumortier and Rousseau unfolding. -/
def seven (X : QuadField) : Prop :=
  X.p01 = 0 ∧ X.q00 = 0 ∧ X.q10 = 0 ∧ X.q01 = -1 ∧ X.q02 = 1

/-- Near-identity analytic choice of coordinates and positive constant time rescaling.
No assertion transports a rotation angle through a shear. -/
def sevenReduction : Prop :=
  ∃ (Y : QuadField → QuadField) (t : QuadField → Point)
    (L : QuadField → (Point →L[ℝ] Point)) (w : QuadField → ℝ),
    AnalyticAt ℝ Y base ∧ AnalyticAt ℝ t base ∧ AnalyticAt ℝ L base ∧ AnalyticAt ℝ w base ∧
    Y base = base ∧ t base = 0 ∧ L base = ContinuousLinearMap.id ℝ Point ∧ w base = 1 ∧
    ∀ᶠ X in 𝓝 base,
      let A := fun p => t X + L X p
      seven (Y X) ∧ Function.Bijective (L X) ∧ 0 < w X ∧
      (∀ p, (Y X).eval (A p) = w X • L X (X.eval p)) ∧
      (∀ m, localZero X m → localZero (Y X) (A m)) ∧
      ∀ C, IsPeriodicOrbit X C → IsPeriodicOrbit (Y X) (A '' C) ∧
        (∀ m, inside C m ↔ inside (A '' C) (A m)) ∧
        (IsLimitCycle X C ↔ IsLimitCycle (Y X) (A '' C)) ∧
        limitCycleMultiplicity X C = limitCycleMultiplicity (Y X) (A '' C)

/-- Local analytic reduction and attainment of all nonempty cases of A there. -/
def SevenParameters : Prop :=
  sevenReduction ∧
  (∀ η > 0, ∀ ρ > 0,
    (∃ X m, seven X ∧ near X η ∧ source X m ∧ closePair X m ρ) ∧
    (∃ X m C, seven X ∧ near X η ∧ source X m ∧ sole (marked X m) C ∧
      doubleCycle X C ∧ oneSided X m C ∧ gap C < ρ)) ∧
  ∃ Y, analyticOne Y ∧ ∀ᶠ t in 𝓝 0, seven (Y t)

/-! ## Normalization, including sequences with ill-conditioned changes of basis -/

/-- The five real parameters in the stretched normal form (2.2). -/
structure Params where
  ε : ℝ
  a₀ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  δ : ℝ

/-- Equation (2.2) at the origin, in stretched coordinates. -/
def normalField (p : Params) : QuadField :=
  ⟨0, 1, -(p.ε^2), 0, 1, -p.δ, 0, 1, 1, p.a₀, p.a₁, 1+p.a₂⟩

/-- Undo X = ε x and Y = y − 1, retaining the normalization of the axes. -/
def beforeStretch (p : Params) : QuadField :=
  let t := p.δ / p.ε
  ⟨p.ε-t, 0, 2*t-p.ε, 0, 1, -t,
   p.a₂, (1-p.a₁)*p.ε, -1-2*p.a₂, p.a₀*p.ε^2, p.a₁*p.ε, 1+p.a₂⟩

/-- Only the preliminary coefficient estimates from Section 2.2. -/
def normalized (p : ℕ → Params) : Prop :=
  (∀ n, 0 < (p n).ε) ∧ Tendsto (fun n => (p n).ε) atTop (𝓝 0) ∧
    ∃ K > 0, ∀ᶠ n in atTop,
      |(p n).a₀| * (p n).ε ≤ K ∧ |(p n).a₁| ≤ K ∧
      |(p n).a₂| ≤ K * (p n).ε ∧ |(p n).δ| ≤ K * (p n).ε^2

/-- One affine change per field, with no bound on its condition number. -/
def FocusNormalization : Prop :=
  ∀ (X : ℕ → QuadField) (m : ℕ → Point) (l ε : ℕ → ℝ),
    (∀ n, 0 < l n ∧ spectrum (X n) (m n) (l n) (ε n) ∧ ∃ C, marked (X n) (m n) C) →
    Tendsto ε atTop (𝓝 0) →
    ∃ (p : ℕ → Params) (L : ℕ → Point ≃ₗ[ℝ] Point), normalized p ∧
      Tendsto (fun n => beforeStretch (p n)) atTop (𝓝 base) ∧
      ∀ᶠ n in atTop, (p n).ε = ε n ∧
        ∀ v, (X n).eval (m n + L n v) = l n • L n ((normalField (p n)).eval v)

/-- Linear contribution to the angular equation in slope coordinates. -/
def M (p : Params) (s : ℝ) : ℝ := 1 + p.ε^2*s^2

/-- Quadratic contribution to the first component on the direction (1,s). -/
def P (p : Params) (s : ℝ) : ℝ := s - p.δ*s^2

/-- Cubic for the angular velocity at infinity. -/
def G (p : Params) (s : ℝ) : ℝ := p.a₀ + p.a₁*s + p.a₂*s^2 + p.δ*s^3

/-- Cubic for parallel linear and quadratic parts, after quartic cancellation. -/
def H (p : Params) (s : ℝ) : ℝ := M p s * P p s - (1 - p.ε^2*s) * G p s

/-- Angular homogeneous cubic, valid also on the vertical direction u = 0. -/
def homG (p : Params) (u v : ℝ) : ℝ :=
  u*(p.a₀*u^2 + p.a₁*u*v + (1+p.a₂)*v^2) - v*(u*v - p.δ*v^2)

/-- Parallelism cubic before division by any component of the direction. -/
def homH (p : Params) (u v : ℝ) : ℝ :=
  (u+v)*(u*v-p.δ*v^2) - (u-p.ε^2*v)*(p.a₀*u^2 + p.a₁*u*v + (1+p.a₂)*v^2)

/-- All real projective zeros, with no simplicity requirement at either endpoint. -/
def rootLocation (p : Params) (ζ : ℝ) : Prop :=
  ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) →
    (homG p u v = 0 → u ≠ 0 ∧ G p (v/u) = 0 ∧ v/u ∈ Ioo (-ζ) (1+ζ)) ∧
    (homH p u v = 0 → u ≠ 0 ∧ H p (v/u) = 0 ∧ v/u ∈ Ioo (-1-ζ) ζ)

/-- The coefficients of s³ are exactly the values at the omitted projective direction. -/
def finiteDirections (p : Params) : Prop :=
  0 < p.δ ∧ p.ε^2 - p.δ + p.ε^2*p.a₂ ≠ 0

/-- Bounded intercept and eventual control of every real projective root. -/
def ProjectiveRoots : Prop :=
  ∀ p : ℕ → Params, normalized p → (∀ n, ∃ C, marked (normalField (p n)) 0 C) →
    (∃ K > 0, ∀ n, |(p n).a₀| ≤ K) ∧ (∀ᶠ n in atTop, finiteDirections (p n)) ∧
    ∀ ζ > 0, ∀ᶠ n in atTop,
      (p n).a₁ ∈ Ioo (-ζ) (1 + ζ) ∧
      rootLocation (p n) ζ

/-- All marked multipliers tend to zero for an interior limiting coefficient. -/
def InteriorAttraction : Prop :=
  ∀ (p : ℕ → Params) (C : ℕ → Orbit) (q : ℝ), normalized p →
    (∀ n, marked (normalField (p n)) 0 (C n)) →
    Tendsto (fun n => (p n).a₁) atTop (𝓝 q) → q ∈ Ioo (0 : ℝ) 1 →
      Tendsto (fun n => floquetMultiplier (normalField (p n)) (C n)) atTop (𝓝 0)

/-! ## Two nonvanishing invariant-line defects. No hypothesis on their order of vanishing. -/

/-- The transverse quadratic coefficient of (2.7). -/
def E (p : Params) (s : ℝ) : ℝ := 1 + p.a₂ + p.δ*s

/-- Coefficient of XZ in the translated transverse velocity. -/
def D (p : Params) (s : ℝ) : ℝ := P p s + deriv (G p) s

/-- The second polynomial test for a finite invariant line. -/
def L (p : Params) (s : ℝ) : ℝ := E p s * M p s - (1 + p.ε^2*s) * D p s

/-- Normal velocity at y = 0 when G vanishes and D is nonzero. -/
def h (p : Params) (c : ℝ) : ℝ := L p c / D p c

/-- x velocity in (2.10) on the line y = 0, computed from the affine chart. -/
def lineVelocity (p : Params) (c x : ℝ) : ℝ :=
  let Z := -M p c / D p c
  let X := (x + h p c - E p c * Z) / D p c
  let u := (normalField p).eval (X, c*X + Z)
  D p c * u.1 + E p c * (u.2 - c * u.1)

/-- The intercept j and derivative d give μ³ without any convention for cube roots. -/
def scaleCube (p : Params) (c : ℝ) : ℝ :=
  let j₀ := lineVelocity p c 0
  let d := deriv (lineVelocity p c) 0
  max (|d|^3) (max ((Real.sqrt |j₀|)^3) |h p c|)

/-- At q = 0 the root of L near 1 gives a small but nonzero cubic defect. -/
def zeroTest (p : ℕ → Params) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∃ K > 0, ∀ᶠ n in atTop,
    let a := p n
    let r := c n
    |r-1| < 1/4 ∧ L a r = 0 ∧ deriv (L a) r ≠ 0 ∧
    (∀ t, |t-1| < 1/4 → L a t = 0 → t = r) ∧ D a r ≠ 0 ∧
    0 < |G a r| ∧ |G a r| ≤ K * Real.exp (-Real.pi / a.ε)

/-- At q = 1 the real root of G gives a strictly negative normalized defect. -/
def oneTest (p : ℕ → Params) : Prop :=
  ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
    (∀ᶠ n in atTop,
      let a := p n
      let r := c n
      G a r = 0 ∧ deriv (G a) r ≠ 0 ∧ (∀ t, G a t = 0 → t = r) ∧
      0 < 4 * deriv (G a) r * a.δ - (iteratedDeriv 2 (G a) r / 2)^2 ∧
      D a r ≠ 0 ∧ h a r < 0 ∧ 0 < scaleCube a r) ∧
    Tendsto (fun n => (p n).ε * Real.log (|h (p n) (c n)| / scaleCube (p n) (c n)))
      atTop atBot

/-- Positive second derivative of the outward displacement around the origin. -/
def positiveBend (X : QuadField) (C : Orbit) : Prop :=
  ∀ z ∈ C, ∃ T R τ r, IsFirstReturnMap X C z z T R τ r ∧
    0 < iteratedDeriv 2 (disp R) 0

/-- Endpoint dichotomy, nonzero defects and eventual curvature at neutral orbits. -/
def LineTests : Prop :=
  ∀ (p : ℕ → Params) (C : ℕ → Orbit) (q : ℝ), normalized p →
    Tendsto (fun n => (p n).a₁) atTop (𝓝 q) →
    (∀ n, marked (normalField (p n)) 0 (C n) ∧
      1 ≤ floquetMultiplier (normalField (p n)) (C n)) →
    ((q = 0 ∧ zeroTest p) ∨ (q = 1 ∧ oneTest p)) ∧
    ∀ᶠ n in atTop, floquetMultiplier (normalField (p n)) (C n) = 1 →
      positiveBend (normalField (p n)) (C n)

end DH5
end
