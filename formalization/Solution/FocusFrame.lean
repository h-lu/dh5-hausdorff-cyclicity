module

public import Solution.Affine

/-! ### Coordinates adapted to the linear focus and to the radial quadratic term -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

def quad (X : QuadField) (v : Point) : Point :=
  (X.p20*v.1^2 + X.p11*v.1*v.2 + X.p02*v.2^2,
   X.q20*v.1^2 + X.q11*v.1*v.2 + X.q02*v.2^2)

theorem eval_add (X : QuadField) (m v : Point) :
    X.eval (m + v) = X.eval m + X.fderivCLM m v + quad X v := by
  ext <;> dsimp [QuadField.eval,QuadField.fderivCLM_apply,quad] <;> ring

theorem quad_smul (X : QuadField) (a : ℝ) (v : Point) :
    quad X (a • v) = a^2 • quad X v := by ext <;> dsimp [quad] <;> ring

theorem quad_pair (X : QuadField) (u v : Point) (x y : ℝ) :
    quad X (x • u + y • v) = x^2 • quad X u +
      (x*y) • (quad X (u+v) - quad X u - quad X v) + y^2 • quad X v := by
  ext <;> dsimp [quad] <;> ring

theorem tr_eq (X : QuadField) (m : Point) :
    tr X m = (X.fderivCLM m (1,0)).1 + (X.fderivCLM m (0,1)).2 := by
  rw [tr,(X.hasFDerivAt_eval m).fderiv]

theorem jac_eq (X : QuadField) (m : Point) :
    jac X m = det2 (X.fderivCLM m (1,0)) (X.fderivCLM m (0,1)) := by
  rw [jac,(X.hasFDerivAt_eval m).fderiv]

theorem ratio_eq {X : QuadField} {m : Point} {l ε : ℝ} (h : spectrum X m l ε) :
    ratio X m = ε := by
  obtain ⟨_,hl,hε,ht,hj⟩ := h
  rw [ratio, hj, ht, show 4*(l^2*(1+ε^2))-(2*l)^2 = (2*l*ε)^2 by ring,
    Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos hε]
  exact mul_div_cancel_left₀ _ (abs_ne_zero.mpr (mul_ne_zero two_ne_zero hl))

theorem spectrum_of_discr {X : QuadField} {m : Point} (he : X.eval m = 0)
    (ht : tr X m ≠ 0) (hj : tr X m ^ 2 < 4 * jac X m) :
    spectrum X m (tr X m / 2) (ratio X m) := by
  have hd := sub_pos.mpr hj
  refine ⟨he,div_ne_zero ht two_ne_zero,
    div_pos (Real.sqrt_pos.2 hd) (abs_pos.mpr ht),by ring,?_⟩
  rw [ratio,div_pow, div_pow, sq_abs, Real.sq_sqrt hd.le]
  field_simp
  ring

theorem spec_rotation {X : QuadField} {m : Point} {l ε : ℝ}
    (hs : spectrum X m l ε) {u : Point} (hu : u ≠ 0) :
    det2 u (X.fderivCLM m u) ≠ 0 := by
  obtain ⟨he,hl,hε,ht,hj⟩ := hs
  have hg : m ∈ (asField X).good := by
    refine ⟨by rw [eval_asField,he], ?_⟩
    rw [tr_asField,jac_asField,ht,hj]
    nlinarith only [mul_pos (sq_pos_of_ne_zero hl) (sq_pos_of_pos hε)]
  have e : det2 u (X.fderivCLM m u) = (asField X).rotation m u := by
    dsimp [det2,QuadField.fderivCLM_apply,asField,FourCycles.Field.rotation,
      FourCycles.Poly.tangent,FourCycles.Poly.dx,FourCycles.Poly.dy]
    ring
  rw [e]
  exact right_ne_zero_of_mul (FourCycles.good_rotation hg hu).ne'

namespace Focus
variable {X : QuadField} {m : Point} {l ε : ℝ}

theorem cayley (A : Point →L[ℝ] Point) (u : Point) :
    A (A u) = ((A (1,0)).1 + (A (0,1)).2) • A u -
      det2 (A (1,0)) (A (0,1)) • u := by
  have he (w : Point) : A w = w.1 • A (1,0) + w.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he (A u), he u]
  ext <;> dsimp [det2] <;> ring

/-- The complex structure of the linearized flow need not be bounded uniformly. -/
def J (X : QuadField) (m : Point) (l ε : ℝ) (u : Point) : Point :=
  (l * ε)⁻¹ • (X.fderivCLM m u - l • u)

theorem basis_det (hs : spectrum X m l ε) {u : Point} (hu : u ≠ 0) :
    det2 u (J X m l ε u) ≠ 0 := by
  have he : det2 u (J X m l ε u) = (l*ε)⁻¹ * det2 u (X.fderivCLM m u) := by
    dsimp [J,det2]; ring
  rw [he]
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero hs.2.1 hs.2.2.1.ne')) (spec_rotation hs hu)

theorem axis (X : QuadField) (m : Point) (l ε : ℝ) :
    ∃ u ≠ 0, det2 (quad X u) (J X m l ε u) = 0 := by
  let v := fun t : ℝ => (t, 1-t^2)
  let f := fun t => det2 (quad X (v t)) (J X m l ε (v t))
  have hc : Continuous f := by
    unfold f quad J det2 v
    fun_prop
  have he : f (-1) = -f 1 := by
    dsimp [f,v,J,quad,det2,QuadField.fderivCLM_apply]
    ring
  have hex : ∃ t, f t = 0 := by
    rcases le_total 0 (f 1) with h|h
    · exact intermediate_value_univ (-1) 1 hc ⟨by linarith,h⟩
    exact intermediate_value_univ 1 (-1) hc ⟨h,by linarith⟩
  obtain ⟨t,ht⟩ := hex
  exact ⟨v t, fun h => by have e : t = 0 := congrArg Prod.fst h; simp [v,e] at h, ht⟩

theorem linear_action (hs : spectrum X m l ε) (u : Point) :
    let v := J X m l ε u
    X.fderivCLM m u = l • (u + ε • v) ∧
    X.fderivCLM m v = l • ((-ε) • u + v) := by
  have h := cayley (X.fderivCLM m) u
  rw [← tr_eq,← jac_eq,hs.2.2.2.1,hs.2.2.2.2] at h
  have hl := hs.2.1
  have hε := hs.2.2.1.ne'
  dsimp only [J]
  constructor
  · ext <;> dsimp <;> field_simp <;> ring
  rw [map_smul, map_sub, map_smul, h]
  ext <;> dsimp <;> field_simp <;> ring

/-- In these coordinates the first component has no pure x² term. -/
def model (ε s a b c d : ℝ) : QuadField :=
  ⟨0,1,-ε,0,s,c,0,ε,1,a,b,s+d⟩

theorem adapted (hs : spectrum X m l ε) :
    ∃ (B : Point ≃ₗ[ℝ] Point) (s a b c d : ℝ),
      ∀ z, X.eval (m + B z) = l • B ((model ε s a b c d).eval z) := by
  obtain ⟨u,hu,hq⟩ := axis X m l ε
  let v := J X m l ε u
  let B := basisMap u v (basis_det hs hu)
  let q := fun w => l⁻¹ • B.symm (quad X w)
  have hv : B (0,1) = v := by simp [B,basisMap_apply]
  have hzero : (q u).1 = 0 := by
    have he := det2_linearEquiv B (B.symm (quad X u)) (0,1)
    rw [B.apply_symm_apply,hv,show det2 (quad X u) v = 0 from hq] at he
    have hz := (mul_eq_zero.mp he.symm).resolve_left (by rw [← hv]; exact det2_linearEquiv_ne_zero B)
    simp only [det2, mul_one, mul_zero, sub_zero] at hz
    simp [q,hz]
  let r := q (u+v) - q u - q v
  refine ⟨B,r.1,(q u).2,r.2,(q v).1,(q v).2 - r.1,fun z => ?_⟩
  have h₀ : (model ε r.1 (q u).2 r.2 (q v).1 ((q v).2 - r.1)).eval z =
      z.1 • ((1:ℝ),ε) + z.2 • (-ε,(1:ℝ)) +
        (z.1^2 • q u + (z.1*z.2) • r + z.2^2 • q v) := by
    ext <;> simp only [model,QuadField.eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hzero] <;> ring
  have hq' (w : Point) : l • B (q w) = quad X w := by
    simp only [q,map_smul,B.apply_symm_apply,smul_smul,mul_inv_cancel₀ hs.2.1,one_smul]
  obtain ⟨h₁,h₂⟩ := linear_action hs u
  have hlin : X.fderivCLM m (B z) = l • B (z.1 • ((1:ℝ),ε) + z.2 • (-ε,(1:ℝ))) := by
    rw [basisMap_apply,map_add,map_smul,map_smul,h₁,h₂]
    change z.1 • l • (u + ε • v) + z.2 • l • ((-ε) • u + v) = _
    rw [map_add,map_smul,map_smul,basisMap_apply,basisMap_apply]
    simp only [one_smul]
    module
  have hquad : quad X (B z) = l • B (z.1^2 • q u + (z.1*z.2) • r + z.2^2 • q v) := by
    rw [basisMap_apply,quad_pair]
    dsimp only [r]
    simp only [map_add,map_sub,map_smul,smul_add,smul_sub]
    simp only [smul_comm l (z.1 ^ 2), smul_comm l (z.1*z.2), smul_comm l (z.2 ^ 2), hq']
  rw [eval_add,hs.1,zero_add,h₀,map_add,smul_add,hlin,hquad]

end Focus
end DH5
end
