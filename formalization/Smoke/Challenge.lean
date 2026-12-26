module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Set.Card

/-! Common definitions from Haibo Lu, I41 (Apache-2.0).
Modified for DH5 by retaining the planar part only (upstream lines 1-238). -/
@[expose] public section

section
noncomputable section
open Filter Topology Set Metric
namespace I41
/-- 2D determinant of two planar vectors `u, v : ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The space `𝒬 = ℝ¹²` of real planar quadratic vector fields of degree at most two. -/
structure QuadField where
  p00 : ℝ
  p10 : ℝ
  p01 : ℝ
  p20 : ℝ
  p11 : ℝ
  p02 : ℝ
  q00 : ℝ
  q10 : ℝ
  q01 : ℝ
  q20 : ℝ
  q11 : ℝ
  q02 : ℝ

namespace QuadField

-- Extensionality by structure cases, avoiding a module-private matcher name.
@[ext] theorem ext {x y : QuadField} :
    x.p00 = y.p00 →
    x.p10 = y.p10 →
    x.p01 = y.p01 →
    x.p20 = y.p20 →
    x.p11 = y.p11 →
    x.p02 = y.p02 →
    x.q00 = y.q00 →
    x.q10 = y.q10 →
    x.q01 = y.q01 →
    x.q20 = y.q20 →
    x.q11 = y.q11 →
    x.q02 = y.q02 → x = y := by
  cases x
  cases y
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  cases h8
  cases h9
  cases h10
  cases h11
  rfl

instance : Zero QuadField where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Add QuadField where
  add X Y := ⟨X.p00 + Y.p00, X.p10 + Y.p10, X.p01 + Y.p01, X.p20 + Y.p20, X.p11 + Y.p11, X.p02 + Y.p02,
    X.q00 + Y.q00, X.q10 + Y.q10, X.q01 + Y.q01, X.q20 + Y.q20, X.q11 + Y.q11, X.q02 + Y.q02⟩

instance : Neg QuadField where
  neg X := ⟨-X.p00, -X.p10, -X.p01, -X.p20, -X.p11, -X.p02,
    -X.q00, -X.q10, -X.q01, -X.q20, -X.q11, -X.q02⟩

instance : Sub QuadField where
  sub X Y := ⟨X.p00 - Y.p00, X.p10 - Y.p10, X.p01 - Y.p01, X.p20 - Y.p20, X.p11 - Y.p11, X.p02 - Y.p02,
    X.q00 - Y.q00, X.q10 - Y.q10, X.q01 - Y.q01, X.q20 - Y.q20, X.q11 - Y.q11, X.q02 - Y.q02⟩

instance : SMul ℝ QuadField where
  smul c X := ⟨c * X.p00, c * X.p10, c * X.p01, c * X.p20, c * X.p11, c * X.p02,
    c * X.q00, c * X.q10, c * X.q01, c * X.q20, c * X.q11, c * X.q02⟩

instance : AddCommGroup QuadField where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ QuadField where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

/-- Linear equivalence between `QuadField` and `Fin 12 → ℝ`. -/
def toFin : QuadField ≃ₗ[ℝ] (Fin 12 → ℝ) where
  toFun X := ![X.p00, X.p10, X.p01, X.p20, X.p11, X.p02,
    X.q00, X.q10, X.q01, X.q20, X.q11, X.q02]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩
  left_inv X := by cases X; rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' X Y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c X := by
    ext i
    fin_cases i <;> rfl


/-- Linear equivalence between `QuadField` and `EuclideanSpace ℝ (Fin 12)`. -/
def toEuclid : QuadField ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 12) :=
  toFin.trans (WithLp.linearEquiv 2 ℝ (Fin 12 → ℝ)).symm

instance : NormedAddCommGroup QuadField :=
  NormedAddCommGroup.induced QuadField (EuclideanSpace ℝ (Fin 12))
    toEuclid.toAddMonoidHom toEuclid.injective

instance : NormedSpace ℝ QuadField :=
  NormedSpace.induced ℝ QuadField (EuclideanSpace ℝ (Fin 12)) toEuclid.toLinearMap

instance : FiniteDimensional ℝ QuadField :=
  FiniteDimensional.of_injective toEuclid.toLinearMap toEuclid.injective

instance : CompleteSpace QuadField :=
  FiniteDimensional.completeSpace ℝ QuadField

/-- Evaluation of a quadratic vector field at `(x, y) : ℝ × ℝ`. -/
def eval (X : QuadField) (p : ℝ × ℝ) : ℝ × ℝ :=
  (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2,
   X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2)


end QuadField
/-- `γ` is an integral curve of `X` on `s ⊆ ℝ`. -/
def IsIntegralCurveOn (X : QuadField) (γ : ℝ → ℝ × ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt γ (X.eval (γ t)) t

/-- `Γ` is a periodic orbit (non-equilibrium closed trajectory) of `X`. -/
def IsPeriodicOrbit (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ∃ T > 0,
    (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t) ∧
    Γ = Set.range γ ∧
    (∃ t, γ t ≠ γ 0)

/-- `T₀ > 0` is the minimal positive period of a parametrization `γ` of `Γ`. -/
def IsMinimalPeriodParam (X : QuadField) (Γ : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (T₀ : ℝ) : Prop :=
  0 < T₀ ∧
  (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
  (∀ t, γ (t + T₀) = γ t) ∧
  Γ = Set.range γ ∧
  (∃ t, γ t ≠ γ 0) ∧
  (∀ T > 0, (∀ t, γ (t + T) = γ t) → T₀ ≤ T)

/-- `Γ` is a limit cycle (an isolated periodic orbit) of `X`. -/
def IsLimitCycle (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit X Γ ∧ ∃ W ∈ 𝓝ˢ Γ, ∀ Γ', IsPeriodicOrbit X Γ' → Γ' ⊆ W → Γ' = Γ

/-- `P` is a smooth first-return map for `Γ` on a transverse section `p₀ + s • n`. -/
def IsFirstReturnMap (X : QuadField) (Γ : Set (ℝ × ℝ)) (p₀ n : ℝ × ℝ) (T₀ : ℝ)
    (P τ : ℝ → ℝ) (δ : ℝ) : Prop :=
  p₀ ∈ Γ ∧
  (∃ γ, γ 0 = p₀ ∧ IsMinimalPeriodParam X Γ γ T₀) ∧
  det2 (X.eval p₀) n ≠ 0 ∧
  0 < δ ∧
  ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ioo (-δ) δ) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) τ (Set.Ioo (-δ) δ) ∧
  P 0 = 0 ∧
  τ 0 = T₀ ∧
  ∀ s ∈ Set.Ioo (-δ) δ, ∃ γ : ℝ → ℝ × ℝ,
    (∀ t ∈ Set.Icc 0 (τ s), HasDerivAt γ (X.eval (γ t)) t) ∧
    γ 0 = p₀ + s • n ∧
    γ (τ s) = p₀ + P s • n ∧
    0 < τ s ∧
    ∀ t ∈ Set.Ioo 0 (τ s), γ t ∉ (fun u => p₀ + u • n) '' Set.Ioo (-δ) δ

/-- Order of the zero of `P(s) - s` at `s = 0` in `ℕ∞` (returning `⊤` if all derivatives vanish). -/
def returnMultiplicity (P : ℝ → ℝ) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n (fun s => P s - s) 0 ≠ 0 }

/-- Floquet multiplier `P'(0)` of a periodic orbit `Γ` (well-definedness independent of section
is proved in `Poincare.lean`). -/
def floquetMultiplier (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℝ :=
  Classical.epsilon fun μ : ℝ =>
    ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ μ = deriv P 0

/-- Multiplicity of a limit cycle `Γ` as the order of the zero of `P(s) - s` at `0`. -/
def limitCycleMultiplicity (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ m = returnMultiplicity P }

/-- Total number of limit cycles of `X` in `ℝ²`, counted with multiplicities. -/
def totalLimitCycleMultiplicity (X : QuadField) : ℕ∞ :=
  ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ),
    ∑ Γ ∈ s, limitCycleMultiplicity X Γ

/-- Hyperbolicity: Floquet multiplier `≠ 1`. -/
def IsHyperbolic (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  floquetMultiplier X Γ ≠ 1

/-- Attracting cycle: `0 < floquetMultiplier < 1`. -/
def IsAttracting (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  0 < floquetMultiplier X Γ ∧ floquetMultiplier X Γ < 1

/-- Repelling cycle: `1 < floquetMultiplier`. -/
def IsRepelling (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  1 < floquetMultiplier X Γ


/-- Total limit cycle multiplicity of `X` restricted to orbits satisfying `P`. -/
def cycleMultiplicityIn (X : QuadField) (P : Set (ℝ × ℝ) → Prop) : ℕ∞ :=
  ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ P Γ),
    ∑ Γ ∈ s, limitCycleMultiplicity X Γ

end I41
end
end

/-! Test of the interfaces only. -/
open I41

/-- Two independent interfaces in the registered planar libraries. -/
theorem DH5Smoke.interfaces :
    (∀ (X : QuadField) (C : Set (ℝ × ℝ)) (p n : ℝ × ℝ) (T : ℝ)
      (P τ : ℝ → ℝ) (r : ℝ), IsFirstReturnMap X C p n T P τ r →
        limitCycleMultiplicity X C = returnMultiplicity P) ∧
    (∀ (u : ℝ → ℝ), ContinuousOn u (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < u t) →
      ∃ φ : ℝ ≃o ℝ, φ 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (u t) t) :=
  by sorry
