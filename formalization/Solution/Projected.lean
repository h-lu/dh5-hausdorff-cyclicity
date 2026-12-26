module

public import Solution.LineBarrier

/-! ### Coefficients on a real direction at infinity -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Line

def A (p : Params) (c : ℝ) := P p c/D p c

def S (p : Params) (c : ℝ) := M p c/D p c

def B (p : Params) (c : ℝ) := S p c*(2*(1-A p c)*E p c - (p.a₂+3*p.δ*c))

def C (p : Params) (c : ℝ) :=
  (S p c)^2*(-(1-A p c)*(E p c)^2+E p c*(p.a₂+3*p.δ*c)-D p c*p.δ)

def R (p : Params) (c : ℝ) := S p c*(-D p c*p.ε^2+2*E p c*p.ε^2*c-(E p c)^2*S p c)

def d (p : Params) (c : ℝ) := 2*A p c*h p c+2+h p c-B p c

def j (p : Params) (c : ℝ) :=
  A p c*(h p c)^2+(2+h p c)*h p c-B p c*h p c+C p c-R p c

def f (p : Params) (c : ℝ) := B p c*h p c-2*C p c+R p c

def field (p : Params) (c : ℝ) : QuadField :=
  ⟨j p c,d p c,f p c,A p c,B p c,C p c,h p c,0,0,0,1,0⟩

variable {p : Params} {c : ℝ}

theorem first (p : Params) (c : ℝ) (v : Point) :
    ((normalField p).eval v).1 =
      (1-p.ε^2*c)*v.1 + P p c*v.1^2 + ((1-2*p.δ*c)*v.1-p.ε^2)*Z c v - p.δ*(Z c v)^2 := by
  dsimp [normalField,QuadField.eval,P,Z]
  ring

theorem eq_aux (hd : D p c ≠ 0) (hg : G p c = 0) (v : Point) :
    dx p c v = A p c*(x p c v+h p c)^2 + (2+h p c)*(x p c v+h p c) +
      B p c*(x p c v+h p c)*(y p c v-1) + C p c*(y p c v-1)^2 + R p c*(y p c v-1) := by
  have hm := Chart.M_pos p c
  have he : S p c*(y p c v-1) = Z c v := by rw [y,S,add_sub_cancel_left]; field_simp
  have hx : x p c v+h p c = D p c*v.1+E p c*Z c v := by rw [x,sub_add_cancel]
  have hb : B p c*(y p c v-1) =
      (2*(1-A p c)*E p c - (p.a₂+3*p.δ*c))*Z c v := by rw [B,← he]; ring
  have hc : C p c*(y p c v-1)^2 =
      (-(1-A p c)*(E p c)^2+E p c*(p.a₂+3*p.δ*c)-D p c*p.δ)*(Z c v)^2 := by rw [C,← he]; ring
  have hr : R p c*(y p c v-1) = (-D p c*p.ε^2+2*E p c*p.ε^2*c-(E p c)^2*S p c)*Z c v := by rw [R,← he]; ring
  dsimp only [dx,linear]
  rw [normal,hg,first p c, mul_right_comm (B p c),hb,hc,hr,hx,h_eq hd]
  unfold A S
  rw [show p.a₂+3*p.δ*c = E p c-(1-2*p.δ*c) by unfold E; ring]
  field_simp
  ring

theorem dx_eq (hd : D p c ≠ 0) (hg : G p c = 0) (v : Point) :
    dx p c v = A p c*(x p c v)^2 + d p c*x p c v + j p c +
      y p c v*(f p c+B p c*x p c v+C p c*y p c v) := by
  rw [eq_aux hd hg]
  unfold d j f
  ring

theorem field_eq (hd : D p c ≠ 0) (hg : G p c = 0) (v : Point) :
    (field p c).eval (project p c v) = linear p c ((normalField p).eval v) := by
  ext
  · change _ = dx p c v
    rw [dx_eq hd hg]
    dsimp [field,QuadField.eval,project]
    ring
  change _ = dy p c v
  rw [dy_eq hd,hg]
  dsimp [field,QuadField.eval,project]
  ring

theorem gap (hd : D p c ≠ 0) :
    -(B p c)^2-4*(1-A p c)*C p c =
      (S p c)^2*(4*Chart.gp p c*p.δ-(p.a₂+3*p.δ*c)^2) := by
  have he : Chart.gp p c = (1-A p c)*D p c := by
    rw [A,sub_mul,div_mul_cancel₀ _ hd,D,Chart.deriv_G]
    ring
  rw [he,B,C]
  ring

theorem line_eq (hd : D p c ≠ 0) (hg : G p c = 0) (r : ℝ) :
    lineVelocity p c r = A p c*r^2+d p c*r+j p c := by
  have he := project_lift hd (r,0)
  rw [← dx_zero,dx_eq hd hg,show x p c (lift p c (r,0)) = r from congrArg Prod.fst he,
    show y p c (lift p c (r,0)) = 0 from congrArg Prod.snd he,zero_mul,add_zero]

theorem cube (hd : D p c ≠ 0) (hg : G p c = 0) :
    scaleCube p c = max (|d p c|^3) (max ((Real.sqrt |j p c|)^3) |h p c|) := by
  have hv : deriv (lineVelocity p c) 0 = d p c := by
    have ht := hasDerivAt_id' (0:ℝ)
    have hd' := (((ht.pow 2).const_mul (A p c)).add (ht.const_mul (d p c))).add_const (j p c)
    rw [funext (line_eq hd hg)]
    exact hd'.deriv.trans (by norm_num)
  simp [scaleCube,hv,line_eq hd hg 0]

end DH5.Line
end
