module

public import Solution.LaneAlign

/-! ### Height variation with a time correction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def heightVar (r w a b : ℝ → ℝ) (t : ℝ) :=
  ρ (r t)*(b t+l (r t)*w t*a t)

def heightTime (q : Data) (r w : ℝ → ℝ) (t : ℝ) :=
  -ρ (r t)*w t+q.h*v (r t)

def corrected (q : Data) (r w a b : ℝ → ℝ) (D t : ℝ) :=
  D*heightVar r w a b t+heightTime q r w t

def launchRatio (r w b : ℝ → ℝ) := l (r 0)+b 0/w 0
def gain (q : Data) (r w a b : ℝ → ℝ) (D t : ℝ) :=
  -(Real.exp t*corrected q r w a b D t)/(ρ (r 0)*w 0)

theorem H_eq (q : Data) (x : ℝ) : ρ x * H q x = q.h*v x := by
  have := vp x
  rw [H,show ρ x*(q.h*v x^2*(1+v x)) = q.h*v x*(v x*ρ x)*(1+v x) by ring,
    weight,m]
  field_simp

theorem H₁_eq (q : Data) (x : ℝ) : H₁ q x = -(1+l x)*H q x := by
  have := vp x
  unfold H₁ l H m
  field_simp; ring

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem heightVar_d (ht : t ∈ Icc 0 T) :
    HasDerivAt (heightVar r w a b)
      (-heightVar r w a b t-q.h*v (r t)*a t) t := by
  have hh := ((ρ_d _).comp t (e.dr ht)).mul ((e.db ht).add
    ((((l_d _).comp t (e.dr ht)).mul (e.dw ht)).mul (e.da ht)))
  convert! hh using 1
  rw [← H_eq]
  simp only [comp_apply,Pi.add_apply,Pi.mul_apply,heightVar,Wr,Ww,W,H₁_eq]
  ring

theorem heightTime_d (ht : t ∈ Icc 0 T) :
    HasDerivAt (heightTime q r w)
      (-heightTime q r w t+q.h*v (r t)*V q (r t) (w t)) t := by
  have hh := (((ρ_d _).comp t (e.dr ht)).neg.mul (e.dw ht)).add
    (((v_d _).comp t (e.dr ht)).const_mul q.h)
  convert! hh using 1
  simp only [comp_apply,Pi.neg_apply,heightTime,W]
  rw [← H_eq]
  linear_combination V q (r t) (w t)*H_eq q (r t)

theorem gain_d (ht : t ∈ Icc 0 T) (D : ℝ) :
    HasDerivAt (gain q r w a b D)
      (-(Real.exp t*(q.h*v (r t)*align q r w a D t))/(ρ (r 0)*w 0)) t := by
  convert! (((Real.hasDerivAt_exp t).mul (((e.heightVar_d ht).const_mul D).add
    (e.heightTime_d ht))).neg.div_const (ρ (r 0)*w 0)) using 1
  simp only [Pi.add_apply,align]
  ring

theorem gain_zero (D : ℝ) : gain q r w a b D 0 =
    1-D*launchRatio r w b-q.h*v (r 0)/(ρ (r 0)*w 0) := by
  have hp := ρp (r 0)
  have hw := e.zero.pos
  rw [gain,Real.exp_zero,corrected,heightVar,heightTime,e.x₀,launchRatio]
  field_simp
  ring

theorem gain_end :
    gain q r w a b (velocity q T r w a) T =
      (velocity q T r w a)*(-deriv f (r 0))*ρ (r T)/free r w T := by
  have ha := e.ap (right_mem_Icc.mpr e.duration.le)
  have hh := e.first_eq
  rw [det] at hh
  have hp := ρp (r 0)
  have hw := e.zero.pos
  have h₁ : corrected q r w a b (velocity q T r w a) T =
      velocity q T r w a * deriv f (r 0)*ρ (r T) := by
    rw [corrected,velocity,heightVar,heightTime,← H_eq]
    rw [W] at hh
    field_simp
    linear_combination ρ (r T)*hh
  rw [gain,h₁,free,Real.exp_neg]
  field_simp

end Transfer

end DH5.Line.Lane
end
