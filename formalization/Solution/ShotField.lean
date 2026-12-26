module

public import Solution.ShotGuard

/-! ### Homogeneous evaluation of the rotated family in the original stretched frame -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

/-- The field parameters for a single shot are c, the square of the spectral
ratio and the rescaled tangent of the angle, in that order. -/
abbrev Param := ℝ × ℝ × ℝ

/-- The coefficients held fixed across the band. -/
structure Law where
  b : ℝ
  τ : ℝ
  h : ℝ

def a : ℝ := 1/2

def angleData (ε β : ℝ) := Real.sin β / (Real.cos β * ε^3)

def point (ε x y w : ℝ) : Point := (x/(ε*w),1+y/w)

namespace Law
variable (L : Law) (q : Param)

def X (ε β c : ℝ) := rotate (exampleField a L.b L.τ c ε) β

def H (c x y : ℝ) := L.τ*(-a*L.b*c*x^2+(a*L.b+a*c+L.b*c)*x*y-(a+L.b+c)*y^2)

def A (y w : ℝ) := -y*(w+L.τ*y)

def B (x y w : ℝ) := (x+y)*w+y^2

def P (x y w : ℝ) := L.A y w - q.2.1*q.2.2*(B x y w+q.2.1*L.H q.1 x y)
def Q (x y w : ℝ) := L.H q.1 x y+q.2.2*(x*(w+y)+q.2.1*L.A y w)

def U (x y w : ℝ) := x*(w+y)+q.2.1*L.P q x y w
def V (x y w : ℝ) := B x y w+q.2.1*L.Q q x y w

def D (x y w : ℝ) := x*L.Q q x y w-y*L.P q x y w
def cross (x y w : ℝ) := x^2*w+q.2.1*L.D q x y w

theorem det (x y w : ℝ) :
    x*L.V q x y w-y*L.U q x y w = L.cross q x y w := by
  unfold U V B cross D; ring

theorem roots (e c x y w : ℝ) : L.D (c,e,0) x y w =
    y^2*w+L.τ*(y-a*x)*(y-L.b*x)*(y-c*x) := by
  dsimp [D,P,Q,A,H]; ring

theorem value (c x y : ℝ) {ε w : ℝ} (he : 0 < ε) (hw : w ≠ 0) :
    (exampleField a L.b L.τ c ε).eval (point ε x y w) =
    ((x*(w+y)+ε^2*L.A y w)/(ε*w^2),(B x y w+ε^2*L.H c x y)/w^2) := by
  ext <;> dsimp [QuadField.eval,point,exampleField,A,H,B] <;> field_simp <;> ring

/-- Physical data of a shot, retaining a positive common time factor. -/
structure Models (ε β : ℝ) : Prop where
  pos : 0 < ε
  forward : 0 < Real.cos β
  square : q.2.1 = ε^2
  tilt : q.2.2 = angleData ε β

variable {q} {ε β : ℝ}
theorem eval (h : Models q ε β) (x y : ℝ) {w : ℝ} (hw : w ≠ 0) :
    (L.X ε β q.1).eval (point ε x y w) = Real.cos β •
      (L.U q x y w/(ε*w^2), L.V q x y w/w^2) := by
  have hc := h.forward
  have he := h.pos
  rw [X,rotate_eval,L.value _ _ _ he hw]
  ext <;> dsimp [turnVec,U,V,P,Q] <;> rw [h.square,h.tilt,angleData] <;> field_simp <;> ring

end Law

theorem angle_bound {ε β : ℝ} (he : 0 < ε) (hc : 1/2 ≤ Real.cos β) :
    |angleData ε β| ≤ 2*|β|/ε^3 := by
  have hp : 0 < Real.cos β := by linarith
  rw [angleData,abs_div,abs_of_pos (by positivity : 0 < Real.cos β * ε^3),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*|β| by positivity)
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.abs_sin_le_abs (x := β),hh] :
    |Real.sin β| ≤ 2*|β| *Real.cos β) (show 0 ≤ ε^3 by positivity) |>.trans_eq (by ring)

end DH5.Three
end
