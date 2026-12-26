module

public import Solution.TopComparison

/-! ### Normal distance and its first variation in the outgoing logarithmic chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart

def Qs (p : Params) (c s : ℝ) := p.a₂+p.δ*(2*s+c)
def M₀ (p : Params) (c s w : ℝ) := (Q p c s+m₁ p s*w)/LogSlope.rise p s w
def M₁ (p : Params) (c s w : ℝ) :=
  (Qs p c s-p.ε^2*w - M₀ p c s w*(Infinity.P' p s+p.ε^2*w))/LogSlope.rise p s w
def tang (p : Params) (s w : ℝ) := -LogSlope.gap p s w / LogSlope.rise p s w

variable {p : Params} {s c w : ℝ}

theorem M₀_deriv (hf : LogSlope.rise p s w ≠ 0) :
    HasDerivAt (fun t => M₀ p c t w) (M₁ p c s w) s := by
  have hu := hasDerivAt_id' s
  have hq : HasDerivAt (Q p c) (Qs p c s) s := by
    convert! ((((hu.add_const c).const_mul p.a₂).const_add p.a₁).add
      ((((hu.pow 2).add (hu.const_mul c)).add_const (c^2)).const_mul p.δ)) using 1
    unfold Qs; ring
  have hm := ((hu.const_mul (p.ε^2)).const_sub 1).mul_const w
  have hd : HasDerivAt (fun t => LogSlope.rise p t w) (Infinity.P' p s+p.ε^2*w) s := by
    convert! (Infinity.P_deriv p s).sub hm using 1
    ring
  have hn : HasDerivAt (fun t => Q p c t + m₁ p t*w) (Qs p c s-p.ε^2*w) s := by
    convert! hq.add hm using 1
    ring
  convert! hn.fun_div hd hf using 1
  unfold M₁ M₀
  field_simp

theorem tang_eq (h : LSimple p c) (hz : G p c = 0) (hf : LogSlope.rise p s w ≠ 0) :
    tang p s w + w/J p c = M₀ p c s w * (s-side p c w) := by
  have hj := J_pos h
  rw [tang,M₀,side]
  field_simp
  rw [LogSlope.gap,LogSlope.rise,factor p c s,hz,← coeff h]
  unfold base; ring

def scaled (p : Params) (w x : ℝ) := -LogSlope.gap p (Real.exp x) w /
  (Real.exp x*LogSlope.rise p (Real.exp x) w)

theorem scaled_eq (p : Params) (w x : ℝ) :
    Real.exp x*scaled p w x = tang p (Real.exp x) w := by
  rw [scaled,tang,← mul_div_assoc,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem scaled_deriv {x : ℝ} (h : LSimple p c) (hz : G p c = 0)
    (hf : LogSlope.rise p (Real.exp x) w ≠ 0) :
    scaled p w x+deriv (scaled p w) x =
      M₀ p c (Real.exp x) w + M₁ p c (Real.exp x) w*(Real.exp x-side p c w) := by
  have hr : Continuous (fun y => LogSlope.rise p (Real.exp y) w) := by
    simp only [LogSlope.rise,P,m₁]; fun_prop
  have he : (fun y => Real.exp y*scaled p w y+w/J p c) =ᶠ[𝓝 x]
      fun y => M₀ p c (Real.exp y) w*(Real.exp y-side p c w) := by
    filter_upwards [hr.continuousAt.eventually_ne hf] with y hy
    rw [scaled_eq,tang_eq h hz hy]
  have hh : DifferentiableAt ℝ (scaled p w) x := by
    apply DifferentiableAt.div (c := fun t => -LogSlope.gap p (Real.exp t) w)
      (d := fun t => Real.exp t*LogSlope.rise p (Real.exp t) w) _ _ (mul_ne_zero (Real.exp_pos _).ne' hf) <;>
      simp only [LogSlope.gap,LogSlope.rise,M,P,G,m₁] <;> fun_prop
  have hd := Real.hasDerivAt_exp x
  have ha := (hd.fun_mul hh.hasDerivAt).add_const (w/J p c)
  have hb := ((M₀_deriv (c := c) hf).comp x hd).fun_mul (hd.sub_const (side p c w))
  have he' := (ha.congr_of_eventuallyEq he.symm).unique hb
  apply mul_left_cancel₀ (Real.exp_pos x).ne'
  simp only [comp_apply] at he'
  linarith only [he']

theorem base_eq (p : Params) : Left.B p = scaled p 0 := by
  funext x; simp [Left.B,scaled,LogSlope.gap,LogSlope.rise]

end DH5.Guide
end
