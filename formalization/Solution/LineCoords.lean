module

public import Solution.LineRoots

/-! ### Projected coordinates and the signed error in the normal component -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Line

def Z (c : ℝ) (v : Point) := v.2-c*v.1

def x (p : Params) (c : ℝ) (v : Point) := D p c*v.1+E p c*Z c v-h p c

def y (p : Params) (c : ℝ) (v : Point) := 1+D p c*Z c v/M p c

def project (p : Params) (c : ℝ) (v : Point) : Point := (x p c v,y p c v)

def lift (p : Params) (c : ℝ) (w : Point) : Point :=
  let z := M p c*(w.2-1)/D p c
  let u := (w.1+h p c-E p c*z)/D p c
  (u,c*u+z)

def linear (p : Params) (c : ℝ) (v : Point) : Point :=
  (D p c*v.1+E p c*Z c v,D p c*Z c v/M p c)

def dx (p : Params) (c : ℝ) (v : Point) := (linear p c ((normalField p).eval v)).1

def dy (p : Params) (c : ℝ) (v : Point) := (linear p c ((normalField p).eval v)).2

theorem det (p : Params) (c : ℝ) (u v : Point) :
    det2 (linear p c u) (linear p c v) = (D p c)^2/M p c * det2 u v := by
  dsimp [linear,Z,det2]
  ring

theorem project_eq (p : Params) (c : ℝ) (v : Point) :
    project p c v = (-h p c,1) + linear p c v := by
  ext <;> dsimp [linear,project,x,y]; ring

@[simp] theorem project_zero (p : Params) (c : ℝ) :
    project p c 0 = (-h p c,1) := by simp [project,x,y,Z]

theorem normal (p : Params) (c : ℝ) (v : Point) :
    Z c ((normalField p).eval v) =
      M p c*v.1 + (1+p.ε^2*c)*Z c v + G p c*v.1^2 + D p c*v.1*Z c v + E p c*(Z c v)^2 := by
  rw [D_eq]
  dsimp [Z,normalField,QuadField.eval,M,G,E]
  ring

theorem deriv_linear {p : Params} {c t : ℝ} {γ : ℝ → Point}
    (hd : HasDerivAt γ ((normalField p).eval (γ t)) t) :
    HasDerivAt (fun r => x p c (γ r)) (dx p c (γ t)) t ∧
    HasDerivAt (fun r => y p c (γ r)) (dy p c (γ t)) t := by
  have hx : HasDerivAt (fun r => (γ r).1) ((normalField p).eval (γ t)).1 t := hd.fst
  have hy : HasDerivAt (fun r => (γ r).2) ((normalField p).eval (γ t)).2 t := hd.snd
  have hz := hy.sub (hx.const_mul c)
  exact ⟨((hx.const_mul (D p c)).add (hz.const_mul (E p c))).sub_const _,
    (((hz.const_mul (D p c)).div_const (M p c))).const_add _⟩

variable {p : Params} {c : ℝ}

theorem lift_project (hd : D p c ≠ 0) (v : Point) :
    lift p c (project p c v) = v := by
  have hm := Chart.M_pos p c
  have h₁ : M p c*(y p c v-1)/D p c = Z c v := by
    rw [y,add_sub_cancel_left]; field_simp
  have h₂ : (x p c v+h p c-E p c*Z c v)/D p c = v.1 := by
    rw [x,sub_add_cancel,add_sub_cancel_right]; field_simp
  dsimp only [lift,project]
  rw [h₁,h₂]
  simp [Z]

theorem project_lift (hd : D p c ≠ 0) (w : Point) :
    project p c (lift p c w) = w := by
  have hm := Chart.M_pos p c
  have h₁ : Z c (lift p c w) = M p c*(w.2-1)/D p c := by
    dsimp [Z,lift]; ring
  ext <;> dsimp only [project,x,y] <;> rw [h₁] <;> try dsimp only [lift]
  all_goals field_simp; ring

theorem h_eq (hd : D p c ≠ 0) :
    h p c = E p c*M p c/D p c - (1+p.ε^2*c) := by
  rw [h,L]; field_simp

theorem dy_eq (hd : D p c ≠ 0) (v : Point) :
    dy p c v = x p c v*y p c v+h p c+(D p c/M p c)*G p c*v.1^2 := by
  have hm := Chart.M_pos p c
  dsimp only [dy,linear]
  rw [normal,x,y,h_eq hd]
  field_simp
  ring

theorem dx_zero (p : Params) (c r : ℝ) :
    dx p c (lift p c (r,0)) = lineVelocity p c r := by
  simp [dx,linear,Z,lift,lineVelocity]

end DH5.Line
end
