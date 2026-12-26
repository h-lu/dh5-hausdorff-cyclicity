module

public import Solution.SideLaw

/-! ### A removable singularity in the outgoing normal coefficient -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart

def vQ (p : Params) (c x r : ℝ) :=
  (p.a₀+p.a₁*r+p.a₂*r^2+p.δ*x*r^3)/(x*r-c)
def vS (p : Params) (c x r : ℝ) :=
  (p.a₁+2*p.a₂*r+3*p.δ*x*r^2-x*vQ p c x r)/(x*r-c)
def vP (p : Params) (x r w : ℝ) := r-p.δ*x*r^2-m₁ p (x*r)*x*w
def vM (p : Params) (c x r w : ℝ) :=
  (vQ p c x r + m₁ p (x*r)*w)/vP p x r w
def vD (p : Params) (c x r w : ℝ) :=
  (vS p c x r - p.ε^2*x*w - vM p c x r w*(Infinity.P' p (x*r)+p.ε^2*x^2*w))/vP p x r w

variable {p : Params} {c x r w : ℝ}

theorem vQ_eq (hz : G p c = 0) (hx : x ≠ 0) (hr : x*r ≠ c) :
    Q p c (x*r) = x^2*vQ (Left.scale p x) c x r := by
  have hh := factor p c (x*r)
  rw [hz,zero_add] at hh
  have hn := sub_ne_zero.mpr hr
  dsimp only [vQ,Left.scale]
  field_simp
  unfold G at hh
  linear_combination -hh

theorem vS_eq (hz : G p c = 0) (hx : x ≠ 0) (hr : x*r ≠ c) :
    Qs p c (x*r) = x*vS (Left.scale p x) c x r := by
  have hn := sub_ne_zero.mpr hr
  have hh := vQ_eq hz hx hr
  rw [vS]
  change Qs p c _ = x*((p.a₁/x+2*p.a₂*r+3*p.δ*x*r^2-x*vQ _ _ _ _)/(x*r-c))
  field_simp
  rw [Qs]
  unfold Q at hh
  linear_combination -hh

theorem vP_eq (p : Params) (x r w : ℝ) :
    LogSlope.rise p (x*r) (x^2*w) = x*vP (Left.scale p x) x r w := by
  dsimp [LogSlope.rise,vP,m₁,P,Left.scale]; ring

theorem vM_eq (hz : G p c = 0) (hx : x ≠ 0) (hr : x*r ≠ c) :
    M₀ p c (x*r) (x^2*w) = x*vM (Left.scale p x) c x r w := by
  rw [M₀,vQ_eq hz hx hr,vP_eq,vM,show m₁ (Left.scale p x) (x*r) = m₁ p (x*r) from rfl]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem vD_eq (hz : G p c = 0) (hx : x ≠ 0) (hr : x*r ≠ c) :
    M₁ p c (x*r) (x^2*w) = vD (Left.scale p x) c x r w := by
  rw [M₁,vM_eq hz hx hr,vS_eq hz hx hr,vP_eq,vD,
    show Infinity.P' (Left.scale p x) (x*r) = Infinity.P' p (x*r) from rfl,
    show (Left.scale p x).ε = p.ε from rfl]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

end DH5.Guide
end
