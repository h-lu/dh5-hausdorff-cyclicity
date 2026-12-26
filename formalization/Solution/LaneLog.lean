module

public import Solution.LaneTrips

/-! ### Uniform logarithmic bounds for side derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

abbrev cost (d : Shot) (U : ℝ → ℝ) := U d.T-U 0
abbrev logD (g : ℝ → ℝ) (x : ℝ) := Real.log (-deriv g x)

variable {p : Params} {c σ K x : ℝ} {Γ : Orbit} {d : Shot} {j g : ℝ → ℝ}
theorem Slide.logarithm (e : Slide p c σ K Γ j x d g)
    {U : ℝ → ℝ} (hh : Budget (coeff p c σ) d.T d.r d.w U) :
    |logD g x+d.T| ≤ |Real.log (factor (unit p c) d)|+
      |Real.log (speed (coeff p c σ) d)| + |Real.log (input (coeff p c σ) j d)|+
      52*cost d U := by
  obtain ⟨a,b,n,f,hf,h₁,h₂⟩ := e.jets
  have he := hf.logarithm hh
  have hi : deriv g x = factor (unit p c) d*deriv f (d.r 0) := by rw [e.first,h₁]
  have hp : 0 < factor (unit p c) d := div_pos (ρp _) (pow_pos e.scale.pos _)
  rw [logD,hi,← mul_neg,Real.log_mul hp.ne' (neg_pos.mpr hf.neg).ne',abs_le]
  unfold input speed
  generalize Real.log (factor (unit p c) d) = X
  generalize Real.log (V (coeff p c σ) (d.r d.T) (d.w d.T)) = Y at *
  generalize Real.log (Plane.initial (law (coeff p c σ)) j (d.r 0)) = Z at *
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,
    le_abs_self X,le_abs_self Y,le_abs_self Z,neg_le_abs X,neg_le_abs Y,neg_le_abs Z]

namespace Trip
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}
variable (e : Trip l p c Γ σ K ω j x d g) (s : Core.Series l p c Γ b a H z k)
    (hs : 0 < a-b*(σ*K)+z (σ*K))
include e s hs

theorem logs : ∃ B ≥ 1, ∀ᶠ i in l, ∀ U,
    Budget (cfg p c σ i) (d i).T (d i).r (d i).w U →
    |logD (g i) (x i)+(d i).T| ≤ B+52*cost (d i) U := by
  have hk := e.long.scale
  let D := (a-b*(σ*K)+z (σ*K))/K^2
  have hd : 0 < D := by unfold D; positivity
  let B := 2+|Real.log (K^2)|+|Real.log D|+|Real.log (ω/4)|+|Real.log (3*ω)|
  have hp := e.toGate.pos
  refine ⟨B,by unfold B; linarith only [abs_nonneg (Real.log (K^2)),abs_nonneg (Real.log D),abs_nonneg (Real.log (ω/4)),abs_nonneg (Real.log (3*ω))],?_⟩
  filter_upwards [e.slide,e.input_bounds,
    (e.factor_limit.log (pow_pos hk 2).ne').abs.eventually_lt_const (lt_add_one _),
    ((e.speed_limit s).log hd.ne').abs.eventually_lt_const (lt_add_one _)]
    with i hi hj hf hv U hu
  apply (hi.logarithm hu).trans
  apply add_le_add_left
  have hh := div_pos hp (by norm_num : (0:ℝ) < 4)
  have hl := Real.log_le_log hh hj.1
  have hr := Real.log_le_log (hh.trans_le hj.1) hj.2.1
  have hm : |Real.log (input (cfg p c σ i) (j i) (d i))| ≤
      |Real.log (ω/4)|+|Real.log (3*ω)| := by
    rw [abs_le]
    constructor <;> linarith only [hl,hr,neg_le_abs (Real.log (ω/4)),le_abs_self (Real.log (3*ω)),
      abs_nonneg (Real.log (ω/4)),abs_nonneg (Real.log (3*ω))]
  unfold B D
  linarith only [hf,hv,hm]

theorem coarse : ∀ᶠ i in l, |logD (g i) (x i)+(d i).T| ≤ (d i).T/100 := by
  obtain ⟨B,_,hB⟩ := e.logs s hs
  filter_upwards [hB,e.slide,e.long.time.eventually (eventually_ge_atTop (200*B))]
    with i hi hj ht
  have hh := hi _ hj.flight.budget
  simp only [cost,tiny,mul_zero,sub_zero] at hh
  change 200*B ≤ (d i).T at ht
  linarith only [hh,ht,hj.arc.duration]

end Trip

end DH5.Line.Lane
end
