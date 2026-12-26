module

public import Solution.ProfileStop

/-! ### Differentiation of homogeneous lifts and radial projection -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem vec_d {a b c : ℝ → ℝ} {x y z t : ℝ} (hx : HasDerivAt a x t)
    (hy : HasDerivAt b y t) (hz : HasDerivAt c z t) :
    HasDerivAt (fun s => vec (a s) (b s) (c s)) (vec x y z) t := by
  have h : HasDerivAt (fun s => ![a s,b s,c s]) ![x,y,z] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hx
    · exact hy
    exact hz
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t h

def tangentPlane (q v : Space) := v - (inner ℝ q v) • q

theorem unit_d {u : ℝ → Space} {t a : ℝ} {v : Space} (hn : 0 < ‖u t‖)
    (hd : HasDerivAt u (‖u t‖⁻¹ • (v-a • u t)) t) :
    HasDerivAt (fun s => unit (u s))
      (tangentPlane (unit (u t)) ((‖u t‖⁻¹)^2 • v)) t := by
  have hr := hd.norm_sq.sqrt (show ‖u t‖ ^ 2 ≠ 0 by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hr
  convert (hr.inv hn.ne').smul hd using 1
  · rfl
  rw [tangentPlane,unit,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  apply PiLp.ext
  intro i
  simp only [Pi.inv_apply,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring

def homog (X : QuadField) (q : Space) : Space :=
  let h := fun a b c d e g : ℝ =>
    a*(q 2)^2 + b*q 0*q 2 + c*q 1*q 2 + d*(q 0)^2 + e*q 0*q 1 + g*(q 1)^2
  vec (h X.p00 X.p10 X.p01 X.p20 X.p11 X.p02)
    (h X.q00 X.q10 X.q01 X.q20 X.q11 X.q02) 0

theorem sphere_field (X : QuadField) (q : Space) : compactField X q = tangentPlane q (homog X q) := by
  have hh (x y : ℝ) : inner ℝ q (vec x y 0) = q 0*x+q 1*y := by
    simp [PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
  simp only [compactField,tangentPlane,homog,hh]

theorem homog_scale (X : QuadField) (q : Space) (s : ℝ) :
    homog X (s • q) = s^2 • homog X q := by
  unfold homog
  dsimp only
  rw [vec_scale]
  simp only [PiLp.smul_apply,smul_eq_mul]
  congr 1 <;> ring

theorem homog_lift {X : QuadField} {m : Point} (hz : X.eval m = 0) (v : Point) (r : ℝ) :
    homog X (liftRay m v r) =
      vec (liftedField X m v r).1 (liftedField X m v r).2 0 := by
  have ha := congrArg Prod.fst hz
  have hb := congrArg Prod.snd hz
  simp only [homog,liftRay,vec_first,vec_second,vec_last]
  dsimp [liftedField,QuadField.fderivCLM_apply,quad,QuadField.eval] at ha hb ⊢
  congr 1
  · linear_combination r^2*ha
  linear_combination r^2*hb

end DH5
end
