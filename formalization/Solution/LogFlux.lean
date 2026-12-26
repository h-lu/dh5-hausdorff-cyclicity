module

public import Solution.LogSlope

/-! ### Cancellation of the angular speed in the first variation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.LogSlope

open Chart intervalIntegral

def width (p : Params) (C : Orbit) (s : ℝ) := gap p s (V C s)
def jac (p : Params) (C : Orbit) (s : ℝ) := first p s (value C s)
def gain (p : Params) (C : Orbit) (a b : ℝ) := Real.exp (∫ s in a..b, jac p C s)
def speed (p : Params) (C : Orbit) (s : ℝ) := rhs p s (value C s)
def stretch (p : Params) (C : Orbit) (s : ℝ) :=
  ((3*p.ε^2*s-1)*V C s - gp p s)/width p C s

variable {p : Params} {C : Orbit} (h : marked (normalField p) 0 C)
include h

theorem jac_eq (s : ℝ) : jac p C s = -H p s*V C s / width p C s ^ 2 := by
  rw [jac,first,exp_value h.2]; rfl

theorem speed_eq (s : ℝ) : speed p C s = rise p s (V C s)/width p C s := by
  rw [speed,rhs,exp_value h.2]; rfl

theorem log_width (s : ℝ) : HasDerivAt (fun t => Real.log (width p C t))
    (stretch p C s - jac p C s) s := by
  have hg : HasDerivAt (G p) (gp p s) s := by
    rw [← deriv_G]
    exact (show DifferentiableAt ℝ (G p) s by unfold G; fun_prop).hasDerivAt
  have hm : HasDerivAt (M p) (2*p.ε^2*s) s := by
    convert! (((hasDerivAt_id' s).pow 2).const_mul (p.ε^2)).const_add 1 using 1
    ring
  have hw := gap_pos h s
  convert! (((hm.mul (deriv_V h s)).sub hg).log hw.ne') using 1
  rw [jac_eq h,stretch,width,rhs_eq,← coeff p s (V C s)]
  change _ = (2*p.ε^2*s*V C s + M p s*(V C s*rise p s (V C s)/gap p s (V C s))-gp p s) /
    gap p s (V C s)
  field_simp
  rw [m₁]; ring

theorem jac_cont : Continuous (jac p C) := by
  rw [funext (jac_eq h)]
  have hc := (lower h).continuous
  apply Continuous.div _ _ (fun s => pow_ne_zero _ (gap_pos h s).ne') <;>
    simp only [gap,H,M,G,P] <;> fun_prop

theorem speed_cont : Continuous (speed p C) := by
  rw [funext (speed_eq h)]
  have hc := (lower h).continuous
  apply Continuous.div _ _ (fun s => (gap_pos h s).ne') <;>
    simp only [gap,rise,m₁,M,G,P] <;> fun_prop

theorem stretch_cont : Continuous (stretch p C) := by
  have hc := (lower h).continuous
  apply Continuous.div _ _ (fun s => (gap_pos h s).ne') <;>
    simp only [gap,gp,M,G] <;> fun_prop

theorem jac_integral (a b : ℝ) : (∫ t in a..b, jac p C t) +
    (Real.log (width p C b) - Real.log (width p C a)) = ∫ t in a..b, stretch p C t := by
  have hs := (stretch_cont h).intervalIntegrable a b (μ := MeasureTheory.volume)
  have hj := (jac_cont h).intervalIntegrable a b (μ := MeasureTheory.volume)
  rw [← integral_eq_sub_of_hasDerivAt (fun t _ => log_width h t) (hs.sub hj),integral_sub hs hj]
  abel

theorem change (a b : ℝ) :
    (∫ t in a..b, speed p C t) = value C b - value C a :=
  integral_eq_sub_of_hasDerivAt (fun t _ => ode h t) ((speed_cont h).intervalIntegrable _ _)

theorem gain_bound {a b : ℝ} (hab : a ≤ b) (N : ℕ)
    (hs : ∀ s ∈ Icc a b, (N:ℝ)*stretch p C s + speed p C s ≤ 0) :
    (gain p C a b * width p C b)^N * V C b ≤ width p C a ^ N * V C a := by
  have hc := ((stretch_cont h).const_mul (N:ℝ)).intervalIntegrable a b
    (μ := MeasureTheory.volume)
  have hv := (speed_cont h).intervalIntegrable a b (μ := MeasureTheory.volume)
  have hh := integral_mono_on (g := fun _ => 0) hab (hc.add hv) intervalIntegrable_const hs
  rw [integral_zero] at hh
  rw [integral_add hc hv,integral_const_mul,change h,← jac_integral h] at hh
  have ha : 0 < width p C a := gap_pos h _
  have hb : 0 < width p C b := gap_pos h _
  rw [← Real.log_le_log_iff (by have := pos_V h.2 b; unfold gain; positivity)
    (by have := pos_V h.2 a; positivity),Real.log_mul (by unfold gain; positivity) (pos_V h.2 b).ne',
    Real.log_mul (pow_ne_zero _ ha.ne') (pos_V h.2 a).ne',Real.log_pow,Real.log_pow,
    gain,Real.log_mul (Real.exp_pos _).ne' hb.ne',Real.log_exp]
  unfold value at hh
  linarith only [hh]

end DH5.LogSlope
end
