module

public import Solution.ChartEstimate
public import I41.Common.Poincare

/-! ### Angular and radial differentials in two elliptic metrics -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Polar

def R (a : ℝ) (z : Point) := z.1^2+a*z.2^2

def ang (a : ℝ) (z v : Point) := det2 z v / R a z

def radial (a : ℝ) (z v : Point) := (z.1*v.1+a*z.2*v.2)/R a z

def change (ε : ℝ) (z : Point) := Real.arctan ((1-ε)*z.1*z.2/R ε z)

def phase (z : Point) := z.1^2/R 1 z

def phaseRate (z v : Point) := (-2*z.1*z.2/R 1 z)*ang 1 z v

variable {a ε t : ℝ} {γ : ℝ → Point} {v z : Point}

theorem pos (ha : 0 < a) (hz : z ≠ 0) : 0 < R a z := by
  unfold R
  by_cases hx : z.1 = 0
  · have hy : z.2 ≠ 0 := fun h => hz (Prod.ext hx h)
    positivity
  positivity

theorem ang_pos (ha : 0 < a) (h : 0 < det2 z v) : 0 < ang a z v :=
  div_pos h (pos ha (fun he => by simp [he,det2] at h))

theorem phaseRate_le (h : 0 < det2 z v) : phaseRate z v ≤ ang 1 z v := by
  apply mul_le_of_le_one_left (ang_pos one_pos h).le
  rw [div_le_iff₀ (pos one_pos (show z ≠ 0 from fun he => by simp [he,det2] at h))]
  unfold R
  nlinarith only [sq_nonneg (z.1+z.2)]

theorem deriv_R (hd : HasDerivAt γ v t) (a : ℝ) :
    HasDerivAt (fun x => R a (γ x)) (2*((γ t).1*v.1+a*(γ t).2*v.2)) t := by
  have hx : HasDerivAt (fun x => (γ x).1) v.1 t := hd.fst
  have hy : HasDerivAt (fun x => (γ x).2) v.2 t := hd.snd
  convert! (hx.fun_pow 2).add ((hy.fun_pow 2).const_mul a) using 1
  ring

theorem deriv_log (hd : HasDerivAt γ v t) (ha : 0 < a) (hz : γ t ≠ 0) :
    HasDerivAt (fun x => Real.log (R a (γ x))/2) (radial a (γ t) v) t := by
  convert! ((deriv_R hd a).log (pos ha hz).ne').div_const 2 using 1
  unfold radial
  ring

theorem deriv_phase (hd : HasDerivAt γ v t) (hz : γ t ≠ 0) :
    HasDerivAt (fun x => phase (γ x)) (phaseRate (γ t) v) t := by
  have hx : HasDerivAt (fun x => (γ x).1) v.1 t := hd.fst
  have hr := pos one_pos hz
  convert! (hx.fun_pow 2).fun_div (deriv_R hd 1) hr.ne' using 1
  unfold phaseRate ang det2
  field_simp
  unfold R
  ring

theorem deriv_change (hd : HasDerivAt γ v t) (he : 0 < ε) (hz : γ t ≠ 0) :
    HasDerivAt (fun x => change ε (γ x)) (ang 1 (γ t) v - ε*ang (ε^2) (γ t) v) t := by
  have hx : HasDerivAt (fun x => (γ x).1) v.1 t := hd.fst
  have hy : HasDerivAt (fun x => (γ x).2) v.2 t := hd.snd
  have hr := pos he hz
  have hr₁ := pos one_pos hz
  have hr₂ := pos (sq_pos_of_pos he) hz
  convert! (((hx.const_mul (1-ε)).fun_mul hy).fun_div (deriv_R hd ε) hr.ne').arctan using 1
  unfold ang det2
  field_simp
  unfold R
  ring

theorem cont_R (hc : Continuous γ) (a : ℝ) : Continuous (fun t => R a (γ t)) := by
  unfold R; fun_prop

variable {f : ℝ → Point}

theorem cont_ang (hc : Continuous γ) (hf : Continuous f) (ha : 0 < a) (hz : ∀ t, γ t ≠ 0) :
    Continuous (fun t => ang a (γ t) (f t)) := by
  apply Continuous.div _ (cont_R hc a) (fun t => (pos ha (hz t)).ne')
  unfold det2; fun_prop

theorem cont_radial (hc : Continuous γ) (hf : Continuous f) (ha : 0 < a) (hz : ∀ t, γ t ≠ 0) :
    Continuous (fun t => radial a (γ t) (f t)) := by
  apply Continuous.div _ (cont_R hc a) (fun t => (pos ha (hz t)).ne')
  fun_prop

theorem cont_phaseRate (hc : Continuous γ) (hf : Continuous f) (hz : ∀ t, γ t ≠ 0) :
    Continuous (fun t => phaseRate (γ t) (f t)) := by
  apply Continuous.mul _ (cont_ang hc hf one_pos hz)
  apply Continuous.div _ (cont_R hc 1) (fun t => (pos one_pos (hz t)).ne')
  fun_prop

end DH5.Polar
end
