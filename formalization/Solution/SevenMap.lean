module

public import Solution.SevenPivot

/-! ### Explicit quadratic coefficients in the seven-parameter slice -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Seven

def weight (X : QuadField) (b : ℝ) := -((lin X b (0,1)).2)⁻¹
def factor (X : QuadField) (b : ℝ) := weight X b*(X.q02+shear X b*X.p02)

def matrix (s d : ℝ) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.id ℝ Point) +
    (d-1) • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) +
    (d*s) • ((ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))

@[simp] theorem mat (s d : ℝ) (p : Point) : matrix s d p = (p.1,d*(p.2+s*p.1)) := by
  ext <;> simp [matrix]; ring

theorem matrix_bij (s : ℝ) {d : ℝ} (hd : d ≠ 0) : Bijective (matrix s d) := by
  let g := fun p : Point => (p.1,p.2/d-s*p.1)
  refine ⟨LeftInverse.injective (g := g) ?_,RightInverse.surjective (g := g) ?_⟩
  · intro p; ext <;> simp [g,hd]
  intro p; ext <;> simp [g]; field_simp

def coeff (X : QuadField) (p : Point) (s d w : ℝ) : QuadField :=
  ⟨w*(X.eval p).1, w*(X.fderivCLM p (1,0)).1, 0,
   w*(X.p20-s*X.p11+s^2*X.p02), w*(X.p11-2*s*X.p02)/d, w*X.p02/d^2,
   0,0,-1,
   w*d*((X.q20+s*X.p20)-s*(X.q11+s*X.p11)+s^2*(X.q02+s*X.p02)),
   w*((X.q11+s*X.p11)-2*s*(X.q02+s*X.p02)),1⟩

theorem lin_split (X : QuadField) (p z : Point) :
    X.fderivCLM p z =
      z.1 • X.fderivCLM p (1,0) + z.2 • X.fderivCLM p (0,1) := by
  rw [← map_smul,← map_smul,← map_add]; congr 1; ext <;> simp

theorem transform {X : QuadField} {p : Point} {s d w : ℝ}
    (hd : d ≠ 0) (he : d = w*(X.q02+s*X.p02))
    (hz : (X.eval p).2+s*(X.eval p).1 = 0)
    (hx : (X.fderivCLM p (0,1)).1 = 0)
    (hy : (X.fderivCLM p (1,0)).2 = s*((X.fderivCLM p (0,1)).2-(X.fderivCLM p (1,0)).1))
    (hw : w*(X.fderivCLM p (0,1)).2 = -1) (z : Point) :
    (coeff X p s d w).eval (matrix s d z) = w • matrix s d (X.eval (p+z)) := by
  rw [eval_add,lin_split,mat,mat]
  rw [coeff]
  generalize X.eval p = u at hz ⊢
  generalize X.fderivCLM p (0,1) = b at hx hy hw ⊢
  generalize X.fderivCLM p (1,0) = a at hy ⊢
  ext <;> dsimp [QuadField.eval,quad] <;> rw [hx]
  · field_simp; ring
  rw [hy]
  linear_combination -w*d*hz - d*(z.2+s*z.1)*hw + d*(z.2+s*z.1)^2*he

end DH5.Seven
end
