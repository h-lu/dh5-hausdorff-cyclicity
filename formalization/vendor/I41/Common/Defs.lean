/- From the author-owned CrossBHalf/Defs.lean. Provenance and file digest in REUSE.md. -/
module

public import I41.PalomarDefinitions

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

@[expose] public section

/-!
# Core Definitions, Euclidean Coefficient Norm, and Affine/Time-Scaling Invariance

Adapted from `TwoSaddlePairs.Defs` (commit `a006a288277f768672139de2d58df51666369df2`),
with `QuadField` equipped with the exact Euclidean (`ℓ₂`) norm on all twelve real coefficients
as required by *Three limit cycles at the transition from a hemicycle to a parabolic graphic*
(v1.1.0), plus `cycleMultiplicityIn` for region-restricted cycle counts with multiplicity.
-/

noncomputable section

open Filter Topology Set Metric

namespace I41


@[simp]
lemma det2_apply (u v : ℝ × ℝ) : det2 u v = u.1 * v.2 - u.2 * v.1 := rfl

lemma det2_self (u : ℝ × ℝ) : det2 u u = 0 := by simp [det2]; ring

lemma det2_antisymm (u v : ℝ × ℝ) : det2 u v = -det2 v u := by simp [det2]; ring

lemma det2_linear (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (L u) (L v) = det2 (L (1, 0)) (L (0, 1)) * det2 u v := by
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, det2_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

lemma det2_clm (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (L u) (L v) = det2 (L (1, 0)) (L (0, 1)) * det2 u v :=
  det2_linear L.toLinearMap u v

lemma det2_linearEquiv (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    det2 (L u) (L v) = det2 (L (1, 0)) (L (0, 1)) * det2 u v :=
  det2_linear L.toLinearMap u v

lemma det2_linearEquiv_ne_zero (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
    det2 (L (1, 0)) (L (0, 1)) ≠ 0 := by
  intro h
  have h1 : det2 (L.symm (L (1, 0))) (L.symm (L (0, 1))) =
      det2 (L.symm (1, 0)) (L.symm (0, 1)) * det2 (L (1, 0)) (L (0, 1)) :=
    det2_linear L.symm.toLinearMap _ _
  simp only [L.symm_apply_apply, h, mul_zero] at h1
  norm_num [det2] at h1

namespace QuadField

/-- Continuous linear equivalence between `QuadField` and `Fin 12 → ℝ`. -/
def toFinCLE : QuadField ≃L[ℝ] (Fin 12 → ℝ) :=
  toFin.toContinuousLinearEquiv

lemma norm_eq_toEuclid (X : QuadField) : ‖X‖ = ‖toEuclid X‖ := rfl

lemma norm_sq_eq (X : QuadField) :
    ‖X‖ ^ 2 =
      X.p00 ^ 2 + X.p10 ^ 2 + X.p01 ^ 2 + X.p20 ^ 2 + X.p11 ^ 2 + X.p02 ^ 2 +
      X.q00 ^ 2 + X.q10 ^ 2 + X.q01 ^ 2 + X.q20 ^ 2 + X.q11 ^ 2 + X.q02 ^ 2 := by
  rw [norm_eq_toEuclid, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Real.norm_eq_abs, sq_abs]
  change X.p00 ^ 2 + (X.p10 ^ 2 + (X.p01 ^ 2 + (X.p20 ^ 2 + (X.p11 ^ 2 + (X.p02 ^ 2 +
    (X.q00 ^ 2 + (X.q10 ^ 2 + (X.q01 ^ 2 + (X.q20 ^ 2 + (X.q11 ^ 2 + X.q02 ^ 2)))))))))) = _
  ring

lemma norm_eq_sqrt (X : QuadField) :
    ‖X‖ = Real.sqrt
      (X.p00 ^ 2 + X.p10 ^ 2 + X.p01 ^ 2 + X.p20 ^ 2 + X.p11 ^ 2 + X.p02 ^ 2 +
       X.q00 ^ 2 + X.q10 ^ 2 + X.q01 ^ 2 + X.q20 ^ 2 + X.q11 ^ 2 + X.q02 ^ 2) := by
  rw [← norm_sq_eq X, Real.sqrt_sq (norm_nonneg X)]
/-- Jacobian matrix of `X` at `p = (x, y)`. -/
def jacobian (X : QuadField) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2, X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2;
     X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2, X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2]

/-- Divergence `∂_x P + ∂_y Q` of `X` at `p = (x, y)`. -/
def div (X : QuadField) (p : ℝ × ℝ) : ℝ :=
  (X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) + (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2)

lemma div_eq_trace (X : QuadField) (p : ℝ × ℝ) :
    X.div p = Matrix.trace (X.jacobian p) := by
  simp [div, jacobian, Matrix.trace]

/-- Linear map corresponding to `X.jacobian p`. -/
def fderivLM (X : QuadField) (p : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v :=
    ((X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) * v.1 + (X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2) * v.2,
     (X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2) * v.1 + (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2) * v.2)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

/-- Continuous linear map corresponding to `X.jacobian p`. -/
def fderivCLM (X : QuadField) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (X.fderivLM p).toContinuousLinearMap

lemma fderivCLM_apply (X : QuadField) (p v : ℝ × ℝ) :
    X.fderivCLM p v =
      ((X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) * v.1 + (X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2) * v.2,
       (X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2) * v.1 + (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2) * v.2) :=
  rfl

lemma det_jacobian_eq_det2 (X : QuadField) (p : ℝ × ℝ) :
    Matrix.det (X.jacobian p) = det2 (X.fderivCLM p (1, 0)) (X.fderivCLM p (0, 1)) := by
  simp [jacobian, Matrix.det_fin_two, fderivCLM_apply, det2]; ring

lemma hasFDerivAt_eval (X : QuadField) (p : ℝ × ℝ) :
    HasFDerivAt X.eval (X.fderivCLM p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h : (fun h : ℝ × ℝ => X.eval (p + h) - X.eval p - (X.fderivCLM p) h) =
      fun h => (X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2,
                X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2) := by
    funext h
    ext <;> dsimp [eval, fderivCLM, fderivLM] <;> ring
  rw [h]
  set C : ℝ := |X.p20| + |X.p11| + |X.p02| + |X.q20| + |X.q11| + |X.q02|
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hC : 0 ≤ C := by positivity
  refine Metric.nhds_basis_ball.eventually_iff.2 ⟨c / (C + 1), by positivity, fun {h} hh => ?_⟩
  have h1 : |h.1| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le h
  have h2 : |h.2| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using norm_snd_le h
  have hfst : |X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2| ≤
      (|X.p20| + |X.p11| + |X.p02|) * ‖h‖ ^ 2 := by
    calc |X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2|
        ≤ |X.p20 * h.1 ^ 2| + |X.p11 * h.1 * h.2| + |X.p02 * h.2 ^ 2| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq (by ring)
      _ = |X.p20| * |h.1| ^ 2 + |X.p11| * |h.1| * |h.2| + |X.p02| * |h.2| ^ 2 := by
          simp [abs_mul, abs_pow]
      _ ≤ |X.p20| * ‖h‖ ^ 2 + |X.p11| * ‖h‖ * ‖h‖ + |X.p02| * ‖h‖ ^ 2 := by
          gcongr
      _ = (|X.p20| + |X.p11| + |X.p02|) * ‖h‖ ^ 2 := by ring
  have hsnd : |X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2| ≤
      (|X.q20| + |X.q11| + |X.q02|) * ‖h‖ ^ 2 := by
    calc |X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2|
        ≤ |X.q20 * h.1 ^ 2| + |X.q11 * h.1 * h.2| + |X.q02 * h.2 ^ 2| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq (by ring)
      _ = |X.q20| * |h.1| ^ 2 + |X.q11| * |h.1| * |h.2| + |X.q02| * |h.2| ^ 2 := by
          simp [abs_mul, abs_pow]
      _ ≤ |X.q20| * ‖h‖ ^ 2 + |X.q11| * ‖h‖ * ‖h‖ + |X.q02| * ‖h‖ ^ 2 := by
          gcongr
      _ = (|X.q20| + |X.q11| + |X.q02|) * ‖h‖ ^ 2 := by ring
  have hnorm : ‖(X.p20 * h.1 ^ 2 + X.p11 * h.1 * h.2 + X.p02 * h.2 ^ 2,
      X.q20 * h.1 ^ 2 + X.q11 * h.1 * h.2 + X.q02 * h.2 ^ 2)‖ ≤ C * ‖h‖ ^ 2 := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact hfst.trans (by
        have : |X.p20| + |X.p11| + |X.p02| ≤ C := by
          dsimp [C]; linarith [abs_nonneg X.q20, abs_nonneg X.q11, abs_nonneg X.q02]
        gcongr)
    · exact hsnd.trans (by
        have : |X.q20| + |X.q11| + |X.q02| ≤ C := by
          dsimp [C]; linarith [abs_nonneg X.p20, abs_nonneg X.p11, abs_nonneg X.p02]
        gcongr)
  refine hnorm.trans ?_
  have hmul : C * ‖h‖ ≤ c := by
    have hlt : ‖h‖ < c / (C + 1) := by simpa [mem_ball_zero_iff] using hh
    have h1' : C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hlt.le hC
    have h2' : C * (c / (C + 1)) ≤ c := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact h1'.trans h2'
  calc C * ‖h‖ ^ 2 = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

private lemma contDiff_toFin_coord (n : WithTop ℕ∞) (i : Fin 12) :
    ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => toFin q.1 i) :=
  ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 12) (φ := fun _ => ℝ) i).comp
    (toFinCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ QuadField (ℝ × ℝ)))).contDiff

lemma contDiff_eval (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => q.1.eval q.2) := by
  have hc : ∀ i, ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => toFin q.1 i) :=
    contDiff_toFin_coord n
  have hx : ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => q.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ n (fun q : QuadField × (ℝ × ℝ) => q.2.2) :=
    contDiff_snd.comp contDiff_snd
  have heq : (fun q : QuadField × (ℝ × ℝ) => q.1.eval q.2) = fun q =>
      (toFin q.1 0 + toFin q.1 1 * q.2.1 + toFin q.1 2 * q.2.2 +
        toFin q.1 3 * q.2.1 ^ 2 + toFin q.1 4 * q.2.1 * q.2.2 + toFin q.1 5 * q.2.2 ^ 2,
       toFin q.1 6 + toFin q.1 7 * q.2.1 + toFin q.1 8 * q.2.2 +
        toFin q.1 9 * q.2.1 ^ 2 + toFin q.1 10 * q.2.1 * q.2.2 + toFin q.1 11 * q.2.2 ^ 2) := by
    funext ⟨X, x, y⟩
    rfl
  rw [heq]
  refine ContDiff.prodMk ?_ ?_
  · exact ((((((hc 0).add ((hc 1).mul hx)).add ((hc 2).mul hy)).add
      ((hc 3).mul (hx.pow 2))).add (((hc 4).mul hx).mul hy)).add ((hc 5).mul (hy.pow 2)))
  · exact ((((((hc 6).add ((hc 7).mul hx)).add ((hc 8).mul hy)).add
      ((hc 9).mul (hx.pow 2))).add (((hc 10).mul hx).mul hy)).add ((hc 11).mul (hy.pow 2)))

lemma contDiff_eval_const (X : QuadField) (n : WithTop ℕ∞) :
    ContDiff ℝ n X.eval := by
  have hx : ContDiff ℝ n (fun p : ℝ × ℝ => p.1) := contDiff_fst
  have hy : ContDiff ℝ n (fun p : ℝ × ℝ => p.2) := contDiff_snd
  have hc : ∀ c : ℝ, ContDiff ℝ n (fun _ : ℝ × ℝ => c) := fun _ => contDiff_const
  refine ContDiff.prodMk ?_ ?_
  · exact ((((((hc X.p00).add ((hc X.p10).mul hx)).add ((hc X.p01).mul hy)).add
      ((hc X.p20).mul (hx.pow 2))).add (((hc X.p11).mul hx).mul hy)).add ((hc X.p02).mul (hy.pow 2)))
  · exact ((((((hc X.q00).add ((hc X.q10).mul hx)).add ((hc X.q01).mul hy)).add
      ((hc X.q20).mul (hx.pow 2))).add (((hc X.q11).mul hx).mul hy)).add ((hc X.q02).mul (hy.pow 2)))

lemma continuous_eval (X : QuadField) : Continuous X.eval :=
  (contDiff_eval_const X 0).continuous

lemma continuous_div (X : QuadField) : Continuous X.div := by
  unfold div
  fun_prop

lemma eval_add (X Y : QuadField) (p : ℝ × ℝ) :
    (X + Y).eval p = X.eval p + Y.eval p := by
  ext
  · change (X.p00 + Y.p00) + (X.p10 + Y.p10) * p.1 + (X.p01 + Y.p01) * p.2 +
        (X.p20 + Y.p20) * p.1 ^ 2 + (X.p11 + Y.p11) * p.1 * p.2 + (X.p02 + Y.p02) * p.2 ^ 2 =
      (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2) +
      (Y.p00 + Y.p10 * p.1 + Y.p01 * p.2 + Y.p20 * p.1 ^ 2 + Y.p11 * p.1 * p.2 + Y.p02 * p.2 ^ 2)
    ring
  · change (X.q00 + Y.q00) + (X.q10 + Y.q10) * p.1 + (X.q01 + Y.q01) * p.2 +
        (X.q20 + Y.q20) * p.1 ^ 2 + (X.q11 + Y.q11) * p.1 * p.2 + (X.q02 + Y.q02) * p.2 ^ 2 =
      (X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2) +
      (Y.q00 + Y.q10 * p.1 + Y.q01 * p.2 + Y.q20 * p.1 ^ 2 + Y.q11 * p.1 * p.2 + Y.q02 * p.2 ^ 2)
    ring

lemma eval_smul (r : ℝ) (X : QuadField) (p : ℝ × ℝ) :
    (r • X).eval p = r • X.eval p := by
  ext
  · change r * X.p00 + (r * X.p10) * p.1 + (r * X.p01) * p.2 +
        (r * X.p20) * p.1 ^ 2 + (r * X.p11) * p.1 * p.2 + (r * X.p02) * p.2 ^ 2 =
      r * (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2)
    ring
  · change r * X.q00 + (r * X.q10) * p.1 + (r * X.q01) * p.2 +
        (r * X.q20) * p.1 ^ 2 + (r * X.q11) * p.1 * p.2 + (r * X.q02) * p.2 ^ 2 =
      r * (X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2)
    ring

lemma ext_of_eval_eq {Y₁ Y₂ : QuadField} (h : ∀ p, Y₁.eval p = Y₂.eval p) : Y₁ = Y₂ := by
  have h00 := h (0, 0)
  have h10 := h (1, 0)
  have hm10 := h (-1, 0)
  have h01 := h (0, 1)
  have h0m1 := h (0, -1)
  have h11 := h (1, 1)
  simp only [eval, Prod.mk.injEq] at h00 h10 hm10 h01 h0m1 h11
  ext <;> linarith

end QuadField
/-! ## Integral curves, periodic orbits, and minimal period -/

/-- Uniqueness of integral curves for `QuadField` on any preconnected set. -/
lemma quadField_ode_unique {X : QuadField} {γ₁ γ₂ : ℝ → ℝ × ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (h₁ : ∀ t ∈ s, HasDerivWithinAt γ₁ (X.eval (γ₁ t)) s t)
    (h₂ : ∀ t ∈ s, HasDerivWithinAt γ₂ (X.eval (γ₂ t)) s t)
    (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ s, γ₁ t = γ₂ t := by
  have hLip : ∀ R : ℝ, ∃ K : NNReal, LipschitzOnWith K X.eval (Metric.closedBall 0 R) := by
    intro R
    set M : ℝ := |X.p10| + |X.p01| + |X.q10| + |X.q01| +
      2 * (|X.p20| + |X.p11| + |X.p02| + |X.q20| + |X.q11| + |X.q02|) * max R 0
    have hM : 0 ≤ M := by positivity
    refine ⟨⟨M, hM⟩, Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun p _ => (X.hasFDerivAt_eval p).hasFDerivWithinAt) (fun p hp => ?_) (convex_closedBall 0 R)⟩
    have hp_norm : ‖p‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 hp).trans (le_max_left R 0)
    have hp1 : |p.1| ≤ max R 0 := (norm_fst_le p).trans hp_norm
    have hp2 : |p.2| ≤ max R 0 := (norm_snd_le p).trans hp_norm
    change ‖X.fderivCLM p‖ ≤ M
    refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
    have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖((X.fderivCLM p) v).1‖
          = |(X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2) * v.1 +
              (X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2) * v.2| := rfl
        _ ≤ (|X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2|) * |v.1| +
            (|X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2|) * |v.2| := by
            have hA : |X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2| ≤
                |X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hB : |X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2| ≤
                |X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact (abs_add_le _ _).trans (add_le_add
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hA (abs_nonneg _)))
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hB (abs_nonneg _))))
        _ ≤ (|X.p10| + 2 * |X.p20| * max R 0 + |X.p11| * max R 0 +
             (|X.p01| + |X.p11| * max R 0 + 2 * |X.p02| * max R 0)) * ‖v‖ := by
            have ha : 0 ≤ |X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2| := by positivity
            have hb : 0 ≤ |X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2| := by positivity
            have h' : (|X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2|) * |v.1| +
                (|X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2|) * |v.2| ≤
                (|X.p10| + 2 * |X.p20| * |p.1| + |X.p11| * |p.2| +
                (|X.p01| + |X.p11| * |p.1| + 2 * |X.p02| * |p.2|)) * ‖v‖ := by
              nlinarith
            refine h'.trans ?_
            gcongr
        _ ≤ M * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
            dsimp [M]
            linarith [abs_nonneg X.p10, abs_nonneg X.p01, abs_nonneg X.p20, abs_nonneg X.p11,
              abs_nonneg X.p02, abs_nonneg X.q10, abs_nonneg X.q01, abs_nonneg X.q20,
              abs_nonneg X.q11, abs_nonneg X.q02,
              mul_nonneg (abs_nonneg X.q20) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.q11) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.q02) (le_max_right R 0)]
    · calc ‖((X.fderivCLM p) v).2‖
          = |(X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2) * v.1 +
              (X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2) * v.2| := rfl
        _ ≤ (|X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2|) * |v.1| +
            (|X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2|) * |v.2| := by
            have hA : |X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2| ≤
                |X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hB : |X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2| ≤
                |X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2| := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans_eq ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact (abs_add_le _ _).trans (add_le_add
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hA (abs_nonneg _)))
              ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hB (abs_nonneg _))))
        _ ≤ (|X.q10| + 2 * |X.q20| * max R 0 + |X.q11| * max R 0 +
             (|X.q01| + |X.q11| * max R 0 + 2 * |X.q02| * max R 0)) * ‖v‖ := by
            have ha : 0 ≤ |X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2| := by positivity
            have hb : 0 ≤ |X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2| := by positivity
            have h' : (|X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2|) * |v.1| +
                (|X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2|) * |v.2| ≤
                (|X.q10| + 2 * |X.q20| * |p.1| + |X.q11| * |p.2| +
                (|X.q01| + |X.q11| * |p.1| + 2 * |X.q02| * |p.2|)) * ‖v‖ := by
              nlinarith
            refine h'.trans ?_
            gcongr
        _ ≤ M * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
            dsimp [M]
            linarith [abs_nonneg X.p10, abs_nonneg X.p01, abs_nonneg X.p20, abs_nonneg X.p11,
              abs_nonneg X.p02, abs_nonneg X.q10, abs_nonneg X.q01, abs_nonneg X.q20,
              abs_nonneg X.q11, abs_nonneg X.q02,
              mul_nonneg (abs_nonneg X.p20) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.p11) (le_max_right R 0),
              mul_nonneg (abs_nonneg X.p02) (le_max_right R 0)]
  have h1c : ContinuousOn γ₁ s := fun t ht => (h₁ t ht).continuousWithinAt
  have h2c : ContinuousOn γ₂ s := fun t ht => (h₂ t ht).continuousWithinAt
  intro t ht
  rcases le_total t₀ t with htt | htt
  · have hsub : Icc t₀ t ⊆ s := hs.Icc_subset ht₀ ht
    have hcompact : IsCompact (Icc t₀ t) := isCompact_Icc
    obtain ⟨R1, hR1⟩ := (hcompact.image_of_continuousOn (h1c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨R2, hR2⟩ := (hcompact.image_of_continuousOn (h2c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨K, hK⟩ := hLip (max R1 R2)
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => X.eval) (K := K) (a := t₀) (b := t)
      (fun _ _ => hK) (h1c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_left _ _)
        (hR1 (mem_image_of_mem _ (Ico_subset_Icc_self hu))))
      (h2c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_right _ _)
        (hR2 (mem_image_of_mem _ (Ico_subset_Icc_self hu))))
      heq (right_mem_Icc.2 htt)
    · have hmem : Icc t₀ t ∈ 𝓝[Ici u] u := Icc_mem_nhdsGE_of_mem hu
      exact ((h₁ u (hsub (Ico_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem
    · have hmem : Icc t₀ t ∈ 𝓝[Ici u] u := Icc_mem_nhdsGE_of_mem hu
      exact ((h₂ u (hsub (Ico_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem
  · have hsub : Icc t t₀ ⊆ s := hs.Icc_subset ht ht₀
    have hcompact : IsCompact (Icc t t₀) := isCompact_Icc
    obtain ⟨R1, hR1⟩ := (hcompact.image_of_continuousOn (h1c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨R2, hR2⟩ := (hcompact.image_of_continuousOn (h2c.mono hsub)).isBounded.subset_closedBall 0
    obtain ⟨K, hK⟩ := hLip (max R1 R2)
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => X.eval) (K := K) (a := t) (b := t₀)
      (fun _ _ => hK) (h1c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_left _ _)
        (hR1 (mem_image_of_mem _ (Ioc_subset_Icc_self hu))))
      (h2c.mono hsub) (fun u hu => ?_)
      (fun u hu => closedBall_subset_closedBall (le_max_right _ _)
        (hR2 (mem_image_of_mem _ (Ioc_subset_Icc_self hu))))
      heq (left_mem_Icc.2 htt)
    · have hmem : Icc t t₀ ∈ 𝓝[Iic u] u := Icc_mem_nhdsLE_of_mem hu
      exact ((h₁ u (hsub (Ioc_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem
    · have hmem : Icc t t₀ ∈ 𝓝[Iic u] u := Icc_mem_nhdsLE_of_mem hu
      exact ((h₂ u (hsub (Ioc_subset_Icc_self hu))).mono hsub).mono_of_mem_nhdsWithin hmem

lemma quadField_ode_unique_univ {X : QuadField} {γ₁ γ₂ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (h₁ : ∀ t, HasDerivAt γ₁ (X.eval (γ₁ t)) t)
    (h₂ : ∀ t, HasDerivAt γ₂ (X.eval (γ₂ t)) t)
    (heq : γ₁ t₀ = γ₂ t₀) :
    ∀ t, γ₁ t = γ₂ t :=
  fun t => quadField_ode_unique isPreconnected_univ (mem_univ t₀)
    (fun s _ => (h₁ s).hasDerivWithinAt) (fun s _ => (h₂ s).hasDerivWithinAt) heq t (mem_univ t)

lemma periodicOrbit_eval_ne_zero {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) : ∀ p ∈ Γ, X.eval p ≠ 0 := by
  rcases hΓ with ⟨γ, T, _, hode, _, rfl, tne, htne⟩
  rintro _ ⟨t₀, rfl⟩ heq
  have hconst : ∀ t, HasDerivAt (fun _ : ℝ => γ t₀) (X.eval ((fun _ : ℝ => γ t₀) t)) t := by
    intro t
    simpa [heq] using hasDerivAt_const t (γ t₀)
  have hsame := quadField_ode_unique_univ hode hconst rfl
  exact htne (by rw [hsame tne, hsame 0])

lemma periodicOrbit_isCompact {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) : IsCompact Γ := by
  rcases hΓ with ⟨γ, T, hT, hode, hper, rfl, _⟩
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hode t).continuousAt
  have himg : Set.range γ = γ '' Set.Icc 0 T := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
      have hper' : Function.Periodic γ T := hper
      refine ⟨t + k • T, ⟨hk.1, by linarith [hk.2]⟩, ?_⟩
      simpa using (hper'.zsmul k t)
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  rw [himg]
  exact isCompact_Icc.image hcont

lemma periodicOrbit_isClosed {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) : IsClosed Γ :=
  (periodicOrbit_isCompact hΓ).isClosed

lemma hasDerivAt_ne_zero_eventually_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {v : E} (hd : HasDerivAt γ v 0) (hv : v ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo 0 ε, γ t ≠ γ 0 := by
  have h := Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hd)
    (c := ‖v‖ / 2) (by positivity)
  rw [Metric.nhds_basis_ball.eventually_iff] at h
  obtain ⟨ε, hε, hbound⟩ := h
  refine ⟨ε, hε, fun t ht => ?_⟩
  have hbt := hbound (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2)
  simp only [zero_add] at hbt
  intro heq
  rw [heq, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at hbt
  have : ‖v‖ * t ≤ (‖v‖ / 2) * t := by simpa [mul_comm] using hbt
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith [ht.1]

lemma exists_isMinimalPeriodParam {X : QuadField} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit X Γ) (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ Γ) :
    ∃ γ T₀, γ 0 = p₀ ∧ IsMinimalPeriodParam X Γ γ T₀ := by
  have hne_eval : X.eval p₀ ≠ 0 := periodicOrbit_eval_ne_zero hΓ p₀ hp₀
  rcases hΓ with ⟨γ₁, T₁, hT₁, hode₁, hper₁, rfl, _⟩
  rcases hp₀ with ⟨t₀, rfl⟩
  let γ : ℝ → ℝ × ℝ := fun t => γ₁ (t + t₀)
  have hode : ∀ t, HasDerivAt γ (X.eval (γ t)) t := by
    intro t
    have hm : HasDerivAt (fun x : ℝ => x + t₀) 1 t := by
      simpa using (hasDerivAt_id t).add_const t₀
    have hcomp := (hode₁ (t + t₀)).scomp t hm
    rw [one_smul] at hcomp
    exact hcomp
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t => (hode t).continuousAt
  have hper₁' : ∀ t, γ (t + T₁) = γ t := fun t => by
    dsimp [γ]
    rw [add_right_comm, hper₁]
  have hrange : Set.range γ₁ = Set.range γ := by
    ext q
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨s - t₀, by simp [γ]⟩
    · rintro ⟨s, rfl⟩; exact ⟨s + t₀, rfl⟩
  obtain ⟨ε, hε, hne_loc⟩ := hasDerivAt_ne_zero_eventually_ne (by simpa [γ] using hode 0) hne_eval
  have hne : ∃ t, γ t ≠ γ 0 := ⟨min (ε / 2) T₁, hne_loc (min (ε / 2) T₁)
    ⟨lt_min (half_pos hε) hT₁, (min_le_left _ _).trans_lt (half_lt_self hε)⟩⟩
  let S : Set ℝ := { T : ℝ | T ∈ Set.Icc (min (ε / 2) T₁) T₁ ∧ ∀ t, γ (t + T) = γ t }
  have hS_closed : IsClosed S := by
    change IsClosed (Icc (min (ε / 2) T₁) T₁ ∩ { T : ℝ | ∀ t, γ (t + T) = γ t })
    refine IsClosed.inter isClosed_Icc ?_
    have : { T : ℝ | ∀ t, γ (t + T) = γ t } = ⋂ t : ℝ, { T : ℝ | γ (t + T) = γ t } := by
      ext T; simp
    rw [this]
    exact isClosed_iInter fun t => isClosed_eq (hcont.comp (continuous_const.add continuous_id)) continuous_const
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed fun _ h => h.1
  have hS_ne : S.Nonempty := ⟨T₁, ⟨min_le_right _ _, le_rfl⟩, hper₁'⟩
  have h_pos_bound : ∀ T > 0, (∀ t, γ (t + T) = γ t) → min (ε / 2) T₁ ≤ T := by
    intro T hT hperT
    by_contra hlt
    push Not at hlt
    have hmem : T ∈ Set.Ioo 0 ε := ⟨hT, hlt.trans_le ((min_le_left _ _).trans (half_lt_self hε).le)⟩
    exact hne_loc T hmem (by simpa [γ] using hperT 0)
  set T₀ : ℝ := sInf S
  have hT₀_mem : T₀ ∈ S := hS_compact.sInf_mem hS_ne
  refine ⟨γ, T₀, ?_, ?_, hode, hT₀_mem.2, hrange, hne, ?_⟩
  · simp [γ]
  · exact lt_of_lt_of_le (lt_min (half_pos hε) hT₁) hT₀_mem.1.1
  · intro T hT hperT
    rcases le_or_gt T T₁ with hle | hgt
    · exact csInf_le hS_compact.bddBelow ⟨⟨h_pos_bound T hT hperT, hle⟩, hperT⟩
    · exact hT₀_mem.1.2.trans hgt.le

lemma minimalPeriod_injOn {X : QuadField} {Γ : Set (ℝ × ℝ)} {γ : ℝ → ℝ × ℝ} {T₀ : ℝ}
    (h : IsMinimalPeriodParam X Γ γ T₀) :
    Set.InjOn γ (Set.Ico 0 T₀) := by
  rcases h with ⟨hT₀, hode, hper, _, _, hmin⟩
  intro t₁ ht₁ t₂ ht₂ heq
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ heq.symm (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  exfalso
  have hper_diff : ∀ s, γ (s + (t₂ - t₁)) = γ s := by
    let γ' : ℝ → ℝ × ℝ := fun s => γ (s + (t₂ - t₁))
    have hode' : ∀ s, HasDerivAt γ' (X.eval (γ' s)) s := fun s => by
      have hm : HasDerivAt (fun x : ℝ => x + (t₂ - t₁)) 1 s := by
        simpa using (hasDerivAt_id s).add_const (t₂ - t₁)
      have hcomp := (hode (s + (t₂ - t₁))).scomp s hm
      rw [one_smul] at hcomp
      exact hcomp
    have heq' : γ' t₁ = γ t₁ := by simp [γ', heq]
    exact fun s => quadField_ode_unique_univ hode' hode heq' s
  have hle' := hmin (t₂ - t₁) (sub_pos.2 hlt) hper_diff
  linarith [ht₁.1, ht₂.2]

/-! ## Limit cycles, Poincaré return map, multiplicity, and stability -/

lemma one_le_returnMultiplicity {P : ℝ → ℝ} (hP0 : P 0 = 0) :
    1 ≤ returnMultiplicity P := by
  refine le_sInf ?_
  rintro _ ⟨n, rfl, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [iteratedDeriv_zero, hP0] at hn
  · exact_mod_cast hn_pos

/-! ## Affine + positive time-scaling pushforward and invariance -/

namespace QuadField

def compPoly2 (x₀ a b y₀ d e : ℝ) (c00 c10 c01 c20 c11 c02 : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (c00 + c10 * x₀ + c01 * y₀ + c20 * x₀ ^ 2 + c11 * x₀ * y₀ + c02 * y₀ ^ 2,
   c10 * a + c01 * d + 2 * c20 * x₀ * a + c11 * (x₀ * d + y₀ * a) + 2 * c02 * y₀ * d,
   c10 * b + c01 * e + 2 * c20 * x₀ * b + c11 * (x₀ * e + y₀ * b) + 2 * c02 * y₀ * e,
   c20 * a ^ 2 + c11 * a * d + c02 * d ^ 2,
   2 * c20 * a * b + c11 * (a * e + b * d) + 2 * c02 * d * e,
   c20 * b ^ 2 + c11 * b * e + c02 * e ^ 2)

private lemma compPoly2_eval (x₀ a b y₀ d e c00 c10 c01 c20 c11 c02 x y : ℝ) :
    let R := compPoly2 x₀ a b y₀ d e c00 c10 c01 c20 c11 c02
    R.1 + R.2.1 * x + R.2.2.1 * y + R.2.2.2.1 * x ^ 2 + R.2.2.2.2.1 * x * y + R.2.2.2.2.2 * y ^ 2 =
      c00 + c10 * (x₀ + a * x + b * y) + c01 * (y₀ + d * x + e * y) +
      c20 * (x₀ + a * x + b * y) ^ 2 + c11 * (x₀ + a * x + b * y) * (y₀ + d * x + e * y) +
      c02 * (y₀ + d * x + e * y) ^ 2 := by
  dsimp [compPoly2]
  ring

/-- Pushforward of `X : QuadField` under an affine equivalence `A` and constant time scaling `c`:
`p ↦ c • A.linear (X.eval (A.symm p))`. -/
def pushforward (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) (X : QuadField) : QuadField :=
  let u₀ := A.symm (0, 0)
  let u₁ := A.symm.linear (1, 0)
  let u₂ := A.symm.linear (0, 1)
  let P' := compPoly2 u₀.1 u₁.1 u₂.1 u₀.2 u₁.2 u₂.2 X.p00 X.p10 X.p01 X.p20 X.p11 X.p02
  let Q' := compPoly2 u₀.1 u₁.1 u₂.1 u₀.2 u₁.2 u₂.2 X.q00 X.q10 X.q01 X.q20 X.q11 X.q02
  let l11 := (A.linear (1, 0)).1
  let l12 := (A.linear (0, 1)).1
  let l21 := (A.linear (1, 0)).2
  let l22 := (A.linear (0, 1)).2
  { p00 := c * (l11 * P'.1 + l12 * Q'.1)
    p10 := c * (l11 * P'.2.1 + l12 * Q'.2.1)
    p01 := c * (l11 * P'.2.2.1 + l12 * Q'.2.2.1)
    p20 := c * (l11 * P'.2.2.2.1 + l12 * Q'.2.2.2.1)
    p11 := c * (l11 * P'.2.2.2.2.1 + l12 * Q'.2.2.2.2.1)
    p02 := c * (l11 * P'.2.2.2.2.2 + l12 * Q'.2.2.2.2.2)
    q00 := c * (l21 * P'.1 + l22 * Q'.1)
    q10 := c * (l21 * P'.2.1 + l22 * Q'.2.1)
    q01 := c * (l21 * P'.2.2.1 + l22 * Q'.2.2.1)
    q20 := c * (l21 * P'.2.2.2.1 + l22 * Q'.2.2.2.1)
    q11 := c * (l21 * P'.2.2.2.2.1 + l22 * Q'.2.2.2.2.1)
    q02 := c * (l21 * P'.2.2.2.2.2 + l22 * Q'.2.2.2.2.2) }

lemma affineEquiv_apply_add (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (p v : ℝ × ℝ) :
    A (p + v) = A p + A.linear v := by
  rw [add_comm, ← vadd_eq_add, AffineEquiv.map_vadd, vadd_eq_add, add_comm]

lemma hasFDerivAt_affineEquiv (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (p : ℝ × ℝ) :
    HasFDerivAt (fun q => A q) A.linear.toContinuousLinearMap p := by
  have heq : (fun q : ℝ × ℝ => A q) =
      fun q => A ((0 : ℝ), (0 : ℝ)) + A.linear.toContinuousLinearMap q := by
    funext q
    have h0q : ((0 : ℝ), (0 : ℝ)) + q = q := zero_add q
    conv_lhs => rw [← h0q, affineEquiv_apply_add]
    rfl
  rw [heq]
  have hd := (hasFDerivAt_const (A ((0 : ℝ), (0 : ℝ))) p).add
    A.linear.toContinuousLinearMap.hasFDerivAt
  convert hd using 1
  simp

@[simp]
lemma pushforward_eval (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) (X : QuadField) (p : ℝ × ℝ) :
    (X.pushforward A c).eval p = c • A.linear (X.eval (A.symm p)) := by
  have hsymm : A.symm p = (A.symm ((0 : ℝ), (0 : ℝ))) +
      p.1 • A.symm.linear ((1 : ℝ), (0 : ℝ)) + p.2 • A.symm.linear ((0 : ℝ), (1 : ℝ)) := by
    have hp : p = ((0 : ℝ), (0 : ℝ)) + (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) := by
      ext <;> simp
    conv_lhs => rw [hp, affineEquiv_apply_add]
    rw [map_add, map_smul, map_smul, ← add_assoc]
  have hlin : ∀ v : ℝ × ℝ,
      A.linear v = v.1 • A.linear ((1 : ℝ), (0 : ℝ)) + v.2 • A.linear ((0 : ℝ), (1 : ℝ)) := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
  have h1 : (A.symm p).1 = (A.symm ((0 : ℝ), (0 : ℝ))).1 + (A.symm.linear ((1 : ℝ), (0 : ℝ))).1 * p.1 +
      (A.symm.linear ((0 : ℝ), (1 : ℝ))).1 * p.2 := by
    rw [hsymm]; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
  have h2 : (A.symm p).2 = (A.symm ((0 : ℝ), (0 : ℝ))).2 + (A.symm.linear ((1 : ℝ), (0 : ℝ))).2 * p.1 +
      (A.symm.linear ((0 : ℝ), (1 : ℝ))).2 * p.2 := by
    rw [hsymm]; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
  rw [hlin (X.eval (A.symm p))]
  ext <;>
  · dsimp [pushforward, eval, compPoly2]
    rw [h1, h2]
    simp only [AffineEquiv.linear_symm]
    ring

/-- Linear map `X ↦ X.pushforward A c`. -/
def pushforwardLM (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) : QuadField →ₗ[ℝ] QuadField where
  toFun := pushforward A c
  map_add' X Y := ext_of_eval_eq fun p => by
    rw [pushforward_eval, eval_add, map_add, smul_add, eval_add, pushforward_eval, pushforward_eval]
  map_smul' r X := ext_of_eval_eq fun p => by
    rw [pushforward_eval, eval_smul, map_smul, smul_comm, RingHom.id_apply, eval_smul, pushforward_eval]

lemma continuous_pushforward (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) :
    Continuous (pushforward A c) :=
  (pushforwardLM A c).continuous_of_finiteDimensional

lemma pushforward_id (X : QuadField) : X.pushforward (AffineEquiv.refl ℝ (ℝ × ℝ)) 1 = X :=
  ext_of_eval_eq fun p => by simp [pushforward_eval]

lemma pushforward_comp (A B : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c₁ c₂ : ℝ) (X : QuadField) :
    (X.pushforward A c₁).pushforward B c₂ = X.pushforward (A.trans B) (c₂ * c₁) :=
  ext_of_eval_eq fun p => by
    simp [pushforward_eval, mul_smul]
    rfl

/-- Homeomorphism `QuadField ≃ₜ QuadField` induced by `pushforward A c` (`c ≠ 0`). -/
def pushforwardHomeomorph (A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)) (c : ℝ) (hc : c ≠ 0) :
    QuadField ≃ₜ QuadField where
  toFun := pushforward A c
  invFun := pushforward A.symm c⁻¹
  left_inv X := by rw [pushforward_comp, AffineEquiv.self_trans_symm, inv_mul_cancel₀ hc, pushforward_id]
  right_inv X := by rw [pushforward_comp, AffineEquiv.symm_trans_self, mul_inv_cancel₀ hc, pushforward_id]
  continuous_toFun := continuous_pushforward A c
  continuous_invFun := continuous_pushforward A.symm c⁻¹

lemma hasDerivAt_affine_comp {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} {X : QuadField}
    {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (X.eval (γ (c * t))) (c * t)) :
    HasDerivAt (fun s => A (γ (c * s))) ((X.pushforward A c).eval (A (γ (c * t)))) t := by
  have h1 : HasDerivAt (fun s => γ (c * s)) (c • X.eval (γ (c * t))) t := by
    have hm : HasDerivAt (fun s : ℝ => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact hγ.scomp t hm
  have hA : HasFDerivAt (fun p : ℝ × ℝ => A p) A.linear.toContinuousLinearMap (γ (c * t)) :=
    hasFDerivAt_affineEquiv A (γ (c * t))
  have h2 := hA.comp_hasDerivAt t h1
  rw [show (X.pushforward A c).eval (A (γ (c * t))) = A.linear (c • X.eval (γ (c * t))) by
    rw [pushforward_eval, AffineEquiv.symm_apply_apply, map_smul]]
  exact h2

lemma isPeriodicOrbit_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {Γ : Set (ℝ × ℝ)} :
    IsPeriodicOrbit (X.pushforward A c) (A '' Γ) ↔ IsPeriodicOrbit X Γ := by
  constructor
  · rintro ⟨γ, T, hT, hode, hper, hrange, tne, htne⟩
    refine ⟨fun t => A.symm (γ (c⁻¹ * t)), c * T, mul_pos hc hT, ?_, ?_, ?_, c * tne, ?_⟩
    · intro t
      have h := hasDerivAt_affine_comp (A := A.symm) (c := c⁻¹) (X := X.pushforward A c)
        (hode (c⁻¹ * t))
      simpa [pushforward_comp, inv_mul_cancel₀ hc.ne', pushforward_id] using h
    · intro t
      have : c⁻¹ * (t + c * T) = c⁻¹ * t + T := by field_simp [hc.ne']
      show A.symm (γ (c⁻¹ * (t + c * T))) = A.symm (γ (c⁻¹ * t))
      rw [this, hper]
    · ext p
      constructor
      · intro hp
        obtain ⟨q, hq, rfl⟩ : ∃ q ∈ A '' Γ, A.symm q = p := ⟨A p, by simpa using hp, A.symm_apply_apply p⟩
        rw [hrange] at hq
        rcases hq with ⟨s, rfl⟩
        exact ⟨c * s, by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]⟩
      · rintro ⟨t, rfl⟩
        have ht : γ (c⁻¹ * t) ∈ A '' Γ := by rw [hrange]; exact ⟨c⁻¹ * t, rfl⟩
        rcases ht with ⟨q, hq, hqe⟩
        simpa [← hqe] using hq
    · intro heq
      apply htne
      have := congrArg A heq
      dsimp only at this
      rwa [A.apply_symm_apply, A.apply_symm_apply, mul_zero, ← mul_assoc, inv_mul_cancel₀ hc.ne',
        one_mul] at this
  · rintro ⟨γ, T, hT, hode, hper, rfl, tne, htne⟩
    refine ⟨fun t => A (γ (c * t)), T / c, div_pos hT hc, ?_, ?_, ?_, tne / c, ?_⟩
    · intro t
      exact hasDerivAt_affine_comp (hode (c * t))
    · intro t
      have : c * (t + T / c) = c * t + T := by field_simp [hc.ne']
      show A (γ (c * (t + T / c))) = A (γ (c * t))
      rw [this, hper]
    · ext p
      constructor
      · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
        exact ⟨t / c, by simp [mul_div_cancel₀ _ hc.ne']⟩
      · rintro ⟨t, rfl⟩
        exact ⟨γ (c * t), ⟨c * t, rfl⟩, rfl⟩
    · intro heq
      apply htne
      have := congrArg A.symm heq
      dsimp only at this
      rwa [A.symm_apply_apply, A.symm_apply_apply, mul_zero, mul_div_cancel₀ _ hc.ne'] at this

private lemma homeomorph_preimage_mem_nhdsSet {E : Type*} [TopologicalSpace E] (h : E ≃ₜ E)
    {S W : Set E} (hW : W ∈ 𝓝ˢ (h '' S)) : h ⁻¹' W ∈ 𝓝ˢ S := by
  rw [mem_nhdsSet_iff_exists] at hW ⊢
  rcases hW with ⟨U, hUo, hSU, hUW⟩
  exact ⟨h ⁻¹' U, hUo.preimage h.continuous, Set.image_subset_iff.1 hSU, Set.preimage_mono hUW⟩

private lemma homeomorph_image_mem_nhdsSet {E : Type*} [TopologicalSpace E] (h : E ≃ₜ E)
    {S W : Set E} (hW : W ∈ 𝓝ˢ S) : h '' W ∈ 𝓝ˢ (h '' S) := by
  rw [mem_nhdsSet_iff_exists] at hW ⊢
  rcases hW with ⟨U, hUo, hSU, hUW⟩
  refine ⟨h.symm ⁻¹' U, hUo.preimage h.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; simpa using hSU hx
  · intro x hx; exact ⟨h.symm x, hUW (by simpa using hx), by simp⟩

lemma isLimitCycle_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {Γ : Set (ℝ × ℝ)} :
    IsLimitCycle (X.pushforward A c) (A '' Γ) ↔ IsLimitCycle X Γ := by
  let hA : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := A.toContinuousAffineEquiv.toHomeomorph
  constructor
  · rintro ⟨hper, W, hW, hiso⟩
    refine ⟨(isPeriodicOrbit_pushforward hc).1 hper, A ⁻¹' W,
      homeomorph_preimage_mem_nhdsSet hA hW, ?_⟩
    · intro Γ' hΓ' hsub
      have h1 : IsPeriodicOrbit (X.pushforward A c) (A '' Γ') := (isPeriodicOrbit_pushforward hc).2 hΓ'
      have h2 : A '' Γ' ⊆ W := image_subset_iff.2 hsub
      have h3 := hiso (A '' Γ') h1 h2
      ext p
      have hp := congrArg (fun S => A p ∈ S) h3
      simpa using hp
  · rintro ⟨hper, W, hW, hiso⟩
    refine ⟨(isPeriodicOrbit_pushforward hc).2 hper, A '' W,
      homeomorph_image_mem_nhdsSet hA hW, ?_⟩
    · intro Γ' hΓ' hsub
      have hpre : Γ' = A '' (A ⁻¹' Γ') := (Set.image_preimage_eq Γ' A.surjective).symm
      rw [hpre]
      have h1 : IsPeriodicOrbit X (A ⁻¹' Γ') :=
        (isPeriodicOrbit_pushforward hc).1 (by rwa [← hpre])
      have h2 : A ⁻¹' Γ' ⊆ W := by
        intro p hp
        rcases hsub hp with ⟨q, hq, hqe⟩
        rwa [← A.injective hqe]
      rw [hiso (A ⁻¹' Γ') h1 h2]

lemma isFirstReturnMap_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    {X : QuadField} {Γ : Set (ℝ × ℝ)} {p₀ n : ℝ × ℝ} {T₀ : ℝ} {P τ : ℝ → ℝ} {δ : ℝ} :
    IsFirstReturnMap X Γ p₀ n T₀ P τ δ →
    IsFirstReturnMap (X.pushforward A c) (A '' Γ) (A p₀) (A.linear n) (T₀ / c)
      P (fun s => τ s / c) δ := by
  rintro ⟨hp₀, ⟨γ, hγ0, hT₀, hode, hper, hrange, hne, hmin⟩, hdet, hδ, hP_cd, hτ_cd, hP0, hτ0, hret⟩
  refine ⟨⟨p₀, hp₀, rfl⟩, ⟨fun t => A (γ (c * t)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hδ, hP_cd, ?_, hP0, ?_, ?_⟩
  · simp [hγ0]
  · exact div_pos hT₀ hc
  · intro t; exact hasDerivAt_affine_comp (hode (c * t))
  · intro t
    have : c * (t + T₀ / c) = c * t + T₀ := by field_simp [hc.ne']
    dsimp only
    rw [this, hper]
  · ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hrange] at hy
      rcases hy with ⟨t, rfl⟩
      exact ⟨t / c, by simp [mul_div_cancel₀ _ hc.ne']⟩
    · rintro ⟨t, rfl⟩
      exact ⟨γ (c * t), by rw [hrange]; exact ⟨c * t, rfl⟩, rfl⟩
  · rcases hne with ⟨t, ht⟩
    exact ⟨t / c, fun heq => ht (by have := congrArg A.symm heq; simpa [hγ0, mul_div_cancel₀ _ hc.ne'] using this)⟩
  · intro T hT hperT
    have hper' : ∀ s, γ (s + c * T) = γ s := fun s => by
      have := congrArg A.symm (hperT (s / c))
      have harg : c * (s / c + T) = s + c * T := by field_simp [hc.ne']
      dsimp only at this
      rw [harg, mul_div_cancel₀ _ hc.ne'] at this
      simpa using this
    have hle := hmin (c * T) (mul_pos hc hT) hper'
    exact (div_le_iff₀ hc).2 (by linarith)
  · simp only [pushforward_eval, AffineEquiv.symm_apply_apply]
    have hs : ∀ u v : ℝ × ℝ, det2 (c • u) v = c * det2 u v := fun u v => by simp [det2]; ring
    rw [hs, det2_linearEquiv A.linear]
    exact mul_ne_zero hc.ne' (mul_ne_zero (det2_linearEquiv_ne_zero A.linear) hdet)
  · exact hτ_cd.div_const c
  · simp [hτ0]
  · intro s hs
    obtain ⟨γs, hode_s, h0_s, hret_s, hpos_s, hfirst_s⟩ := hret s hs
    refine ⟨fun t => A (γs (c * t)),
      fun t ht => hasDerivAt_affine_comp (hode_s (c * t) ⟨mul_nonneg hc.le ht.1, (le_div_iff₀' hc).1 ht.2⟩),
      ?_, ?_, div_pos hpos_s hc, ?_⟩
    · simp only [mul_zero, h0_s]
      exact affineEquiv_apply_add A p₀ (s • n) |>.trans (by simp)
    · simp only [mul_div_cancel₀ _ hc.ne', hret_s]
      exact affineEquiv_apply_add A p₀ (P s • n) |>.trans (by simp)
    · intro t ht ⟨u, hu, hueq⟩
      have hmem : c * t ∈ Set.Ioo 0 (τ s) :=
        ⟨mul_pos hc ht.1, (lt_div_iff₀' hc).1 ht.2⟩
      apply hfirst_s (c * t) hmem
      refine ⟨u, hu, ?_⟩
      have := congrArg A.symm hueq
      have hsub : A.symm (A p₀ + u • A.linear n) = p₀ + u • n := by
        rw [affineEquiv_apply_add A.symm (A p₀) (u • A.linear n)]
        simp
      simpa [hsub] using this

lemma floquetMultiplier_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    floquetMultiplier (X.pushforward A c) (A '' Γ) = floquetMultiplier X Γ := by
  have hset : (fun μ : ℝ => ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap (X.pushforward A c) (A '' Γ) p₀ n T₀ P τ δ ∧ μ = deriv P 0) =
      (fun μ : ℝ => ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ μ = deriv P 0) := by
    funext μ
    apply propext
    constructor
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      have hback := isFirstReturnMap_pushforward (A := A.symm) (inv_pos.2 hc) hret
      have hX' : (X.pushforward A c).pushforward A.symm c⁻¹ = X := by
        rw [pushforward_comp, AffineEquiv.self_trans_symm, inv_mul_cancel₀ hc.ne', pushforward_id]
      have hΓ' : A.symm '' (A '' Γ) = Γ := by ext p; simp
      rw [hX', hΓ'] at hback
      exact ⟨_, _, _, P, _, δ, hback, rfl⟩
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      exact ⟨_, _, _, P, _, δ, isFirstReturnMap_pushforward hc hret, rfl⟩
  simp only [floquetMultiplier, hset]

lemma limitCycleMultiplicity_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    limitCycleMultiplicity (X.pushforward A c) (A '' Γ) = limitCycleMultiplicity X Γ := by
  have hset : { m : ℕ∞ | ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap (X.pushforward A c) (A '' Γ) p₀ n T₀ P τ δ ∧ m = returnMultiplicity P } =
      { m : ℕ∞ | ∃ p₀ n T₀ P τ δ,
      IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ m = returnMultiplicity P } := by
    ext m
    constructor
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      have hback := isFirstReturnMap_pushforward (A := A.symm) (inv_pos.2 hc) hret
      have hX' : (X.pushforward A c).pushforward A.symm c⁻¹ = X := by
        rw [pushforward_comp, AffineEquiv.self_trans_symm, inv_mul_cancel₀ hc.ne', pushforward_id]
      have hΓ' : A.symm '' (A '' Γ) = Γ := by ext p; simp
      rw [hX', hΓ'] at hback
      exact ⟨_, _, _, P, _, δ, hback, rfl⟩
    · rintro ⟨p₀, n, T₀, P, τ, δ, hret, rfl⟩
      exact ⟨_, _, _, P, _, δ, isFirstReturnMap_pushforward hc hret, rfl⟩
  simp only [limitCycleMultiplicity, hset]

lemma totalLimitCycleMultiplicity_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) :
    totalLimitCycleMultiplicity (X.pushforward A c) = totalLimitCycleMultiplicity X := by
  classical
  simp only [totalLimitCycleMultiplicity]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    let s' : Finset (Set (ℝ × ℝ)) := s.image (fun Γ => A ⁻¹' Γ)
    have hs' : ∀ Γ' ∈ s', IsLimitCycle X Γ' := by
      intro Γ' hΓ'
      rcases Finset.mem_image.1 hΓ' with ⟨Γ, hΓ, rfl⟩
      have hΓlim := hs Γ hΓ
      rwa [← isLimitCycle_pushforward (A := A) hc, Set.image_preimage_eq Γ A.surjective]
    have hinj : Set.InjOn (fun Γ : Set (ℝ × ℝ) => A ⁻¹' Γ) (s : Set (Set (ℝ × ℝ))) := by
      intro Γ₁ _ Γ₂ _ heq
      have := congrArg (fun S => A '' S) heq
      simpa [Set.image_preimage_eq _ A.surjective] using this
    calc ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) Γ
        = ∑ Γ ∈ s, limitCycleMultiplicity X (A ⁻¹' Γ) := by
          refine Finset.sum_congr rfl fun Γ _ => ?_
          conv_lhs => rw [← Set.image_preimage_eq Γ A.surjective, limitCycleMultiplicity_pushforward hc]
      _ = ∑ Γ' ∈ s', limitCycleMultiplicity X Γ' := by
          rw [Finset.sum_image (fun Γ₁ h1 Γ₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ),
          ∑ Γ ∈ s, limitCycleMultiplicity X Γ := le_iSup_of_le s' (le_iSup_of_le hs' le_rfl)
  · refine iSup₂_le fun s hs => ?_
    let s' : Finset (Set (ℝ × ℝ)) := s.image (fun Γ => A '' Γ)
    have hs' : ∀ Γ' ∈ s', IsLimitCycle (X.pushforward A c) Γ' := by
      intro Γ' hΓ'
      rcases Finset.mem_image.1 hΓ' with ⟨Γ, hΓ, rfl⟩
      exact (isLimitCycle_pushforward hc).2 (hs Γ hΓ)
    have hinj : Set.InjOn (fun Γ : Set (ℝ × ℝ) => A '' Γ) (s : Set (Set (ℝ × ℝ))) := by
      intro Γ₁ _ Γ₂ _ heq
      ext p
      have := congrArg (fun S => A p ∈ S) heq
      simpa using this
    calc ∑ Γ ∈ s, limitCycleMultiplicity X Γ
        = ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) (A '' Γ) := by
          refine Finset.sum_congr rfl fun Γ _ => (limitCycleMultiplicity_pushforward hc X Γ).symm
      _ = ∑ Γ' ∈ s', limitCycleMultiplicity (X.pushforward A c) Γ' := by
          rw [Finset.sum_image (fun Γ₁ h1 Γ₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle (X.pushforward A c) Γ),
          ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) Γ :=
          le_iSup_of_le s' (le_iSup_of_le hs' le_rfl)

lemma isHyperbolic_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    IsHyperbolic (X.pushforward A c) (A '' Γ) ↔ IsHyperbolic X Γ := by
  simp only [IsHyperbolic, floquetMultiplier_pushforward hc]

lemma isAttracting_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    IsAttracting (X.pushforward A c) (A '' Γ) ↔ IsAttracting X Γ := by
  simp only [IsAttracting, floquetMultiplier_pushforward hc]

lemma isRepelling_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) (Γ : Set (ℝ × ℝ)) :
    IsRepelling (X.pushforward A c) (A '' Γ) ↔ IsRepelling X Γ := by
  simp only [IsRepelling, floquetMultiplier_pushforward hc]

end QuadField


lemma cycleMultiplicityIn_pushforward {A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)} {c : ℝ} (hc : 0 < c)
    (X : QuadField) {P Q : Set (ℝ × ℝ) → Prop}
    (hPQ : ∀ Γ, Q (A '' Γ) ↔ P Γ) :
    cycleMultiplicityIn (X.pushforward A c) Q = cycleMultiplicityIn X P := by
  classical
  simp only [cycleMultiplicityIn]
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    let s' : Finset (Set (ℝ × ℝ)) := s.image (fun Γ => A ⁻¹' Γ)
    have hs' : ∀ Γ' ∈ s', IsLimitCycle X Γ' ∧ P Γ' := by
      intro Γ' hΓ'
      rcases Finset.mem_image.1 hΓ' with ⟨Γ, hΓ, rfl⟩
      have hΓlim := hs Γ hΓ
      have himg : A '' (A ⁻¹' Γ) = Γ := Set.image_preimage_eq Γ A.surjective
      refine ⟨?_, (hPQ (A ⁻¹' Γ)).1 (by rw [himg]; exact hΓlim.2)⟩
      rw [← QuadField.isLimitCycle_pushforward (A := A) hc, himg]
      exact hΓlim.1
    have hinj : Set.InjOn (fun Γ : Set (ℝ × ℝ) => A ⁻¹' Γ) (s : Set (Set (ℝ × ℝ))) := by
      intro Γ₁ _ Γ₂ _ heq
      have := congrArg (fun S => A '' S) heq
      simpa [Set.image_preimage_eq _ A.surjective] using this
    calc ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) Γ
        = ∑ Γ ∈ s, limitCycleMultiplicity X (A ⁻¹' Γ) := by
          refine Finset.sum_congr rfl fun Γ _ => ?_
          conv_lhs => rw [← Set.image_preimage_eq Γ A.surjective,
            QuadField.limitCycleMultiplicity_pushforward hc]
      _ = ∑ Γ' ∈ s', limitCycleMultiplicity X Γ' := by
          rw [Finset.sum_image (fun Γ₁ h1 Γ₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ P Γ),
          ∑ Γ ∈ s, limitCycleMultiplicity X Γ := le_iSup_of_le s' (le_iSup_of_le hs' le_rfl)
  · refine iSup₂_le fun s hs => ?_
    let s' : Finset (Set (ℝ × ℝ)) := s.image (fun Γ => A '' Γ)
    have hs' : ∀ Γ' ∈ s', IsLimitCycle (X.pushforward A c) Γ' ∧ Q Γ' := by
      intro Γ' hΓ'
      rcases Finset.mem_image.1 hΓ' with ⟨Γ, hΓ, rfl⟩
      exact ⟨(QuadField.isLimitCycle_pushforward hc).2 (hs Γ hΓ).1, (hPQ Γ).2 (hs Γ hΓ).2⟩
    have hinj : Set.InjOn (fun Γ : Set (ℝ × ℝ) => A '' Γ) (s : Set (Set (ℝ × ℝ))) := by
      intro Γ₁ _ Γ₂ _ heq
      ext p
      have := congrArg (fun S => A p ∈ S) heq
      simpa using this
    calc ∑ Γ ∈ s, limitCycleMultiplicity X Γ
        = ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) (A '' Γ) := by
          refine Finset.sum_congr rfl fun Γ _ =>
            (QuadField.limitCycleMultiplicity_pushforward hc X Γ).symm
      _ = ∑ Γ' ∈ s', limitCycleMultiplicity (X.pushforward A c) Γ' := by
          rw [Finset.sum_image (fun Γ₁ h1 Γ₂ h2 heq => hinj h1 h2 heq)]
      _ ≤ ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle (X.pushforward A c) Γ ∧ Q Γ),
          ∑ Γ ∈ s, limitCycleMultiplicity (X.pushforward A c) Γ :=
          le_iSup_of_le s' (le_iSup_of_le hs' le_rfl)

end I41
