module

public import Solution.Lane

/-! ### Coefficients of the two variational equations on a side -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable (q : Data)

theorem P_d (r : ℝ) : HasDerivAt (P q) (P₁ q r) r := by
  convert! (((v_d r).const_mul q.d).const_add q.p).add (((v_d r).fun_pow 2).const_mul q.j) using 1
  unfold P₁; ring
theorem P₁_d (r : ℝ) : HasDerivAt (P₁ q) (P₂ q r) r := by
  convert! ((v_d r).const_mul q.d).neg.sub (((v_d r).fun_pow 2).const_mul (2*q.j)) using 1
  unfold P₂; ring
theorem Q_d (r : ℝ) : HasDerivAt (Q q) (Q₁ q r) r := ((m_d r).const_mul _).const_add _
theorem Q₁_d (r : ℝ) : HasDerivAt (Q₁ q) (Q₂ q r) r := (dm_d r).const_mul _
theorem R_d (r : ℝ) : HasDerivAt (R q) (R₁ q r) r := by
  convert! ((m_d r).fun_pow 2).const_mul q.C using 1
  unfold R₁; ring
theorem R₁_d (r : ℝ) : HasDerivAt (R₁ q) (R₂ q r) r := by
  convert! ((m_d r).const_mul (2*q.C)).mul (dm_d r) using 1
  unfold R₂; ring
theorem H_d (r : ℝ) : HasDerivAt (H q) (H₁ q r) r := by
  convert! (((v_d r).fun_pow 2).const_mul q.h).mul ((v_d r).const_add 1) using 1
  unfold H₁; ring

theorem V_d : Plane.Rule (V q) (Vr q) (Vw q) := by
  intro x y a b t hx hy
  convert! (((P_d q _).comp t hx).add (((Q_d q _).comp t hx).mul hy)).add
    (((R_d q _).comp t hx).mul (hy.fun_pow 2)) using 1
  unfold Vr Vw; dsimp; ring

theorem Vr_d : Plane.Rule (Vr q) (Vrr q) (Vrw q) := by
  intro x y a b t hx hy
  convert! (((P₁_d q _).comp t hx).add (((Q₁_d q _).comp t hx).mul hy)).add
    (((R₁_d q _).comp t hx).mul (hy.fun_pow 2)) using 1
  unfold Vrr Vrw; dsimp; ring

theorem Vw_d : Plane.Rule (Vw q) (Vrw q) (fun r _ => 2*R q r) := by
  intro x y a b t hx hy
  convert! ((Q_d q _).comp t hx).add ((((R_d q _).comp t hx).const_mul 2).mul hy) using 1
  unfold Vrw; dsimp; ring

theorem W_d : Plane.Rule (W q) (Wr q) (Ww q) := by
  intro x y a b t hx hy
  convert! (hy.neg.add ((((l_d _).comp t hx).mul (V_d q hx hy)).mul hy)).add
    ((H_d q _).comp t hx) using 1
  unfold Wr Ww; dsimp; ring

theorem trace_d : Plane.Rule (law q).trace (Tr q) (Tw q) := by
  intro x y a b t hx hy
  convert! (Vr_d q hx hy).neg.add ((((l_d _).comp t hx).mul
    ((V_d q hx hy).add ((Vw_d q hx hy).mul hy))).const_add (-1)) using 1
  unfold Tr Tw; dsimp; ring

theorem smooth : Plane.Smooth (law q) := by
  have hm := m_smooth
  refine ⟨?_,?_,?_,W_d q,trace_d q⟩
  · dsimp only [law,uncurry,V,P,Q,R,v]; fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : Point => W q z.1 z.2)
    unfold W l V P Q R H v; fun_prop
  intro x y a b t hx hy
  convert! (V_d q hx hy).neg using 1
  dsimp [law]; ring

end DH5.Line.Lane
end
