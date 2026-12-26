module

public import Solution.LaneEvaluate

/-! ### Launch slopes and small terminal residuals along a sequence -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

theorem slant_tilt {ω r H : ℝ} (hp : 0 < ω) (hs : ω ≤ cap)
    (hr : v r ≤ 1/10) (hh : |H| ≤ 1) : Tilt (slant ω H) r ω := by
  have he : deriv (slant ω H) = slope ω H := funext fun _ => (slant_d _ _ _).deriv
  have hw := hs.trans (by norm_num [cap] : cap ≤ 1/100)
  have h₀ : |ω*H| ≤ 1/100 := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_right hp.le hh).trans hw
  have ha : 0.9 ≤ 1+ω*H := by linarith only [(abs_le.mp h₀).1]
  have hb : 1+ω*H ≤ 1.1 := by linarith only [(abs_le.mp h₀).2]
  have hv := vp r
  have hl (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 4) :
      0.9 ≤ ω+(1+ω*H)*(1+d*v r) ∧ ω+(1+ω*H)*(1+d*v r) ≤ 3 := by
    constructor
    · linarith only [hp,ha,le_mul_of_one_le_right (by linarith only [ha] : 0 ≤ 1+ω*H)
        (le_add_of_nonneg_right (mul_nonneg hd hv.le))]
    linarith only [hw,mul_le_mul hb (add_le_add_right (mul_le_mul hu hr hv.le
      (by norm_num)) 1) (by positivity) (by norm_num)]
  have h₁ := hl 2 (by norm_num) (by norm_num)
  have h₂ := hl 4 (by norm_num) (by norm_num)
  rw [Tilt,dd,he,(slope_d _ _ _).deriv,θ,min_eq_right (by linarith only [hr] : v r ≤ 1),
    slope,accel,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun _ => ?_⟩ <;>
    linarith only [mul_le_mul_of_nonneg_left h₁.1 hv.le,
      mul_le_mul_of_nonneg_left h₁.2 hv.le,mul_le_mul_of_nonneg_left h₂.1 hv.le,
      mul_le_mul_of_nonneg_left h₂.2 hv.le,hv]

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}

theorem tilt_far (e : Along p Γ c) (hl : ↑l ≤ (atTop : Filter ℕ)) (hs : σ^2 = 1)
    (hp : 0 < M⁻¹) (hw : M⁻¹ ≤ cap) (hr : Tendsto (width p c Γ σ M) l atTop) :
    ∀ᶠ i in l, Tilt (sloped p c σ M i) (loc p c Γ σ M i) M⁻¹ := by
  have hh := e.lim.height.abs.mono_left hl
  rw [abs_zero] at hh
  filter_upwards [hr.eventually (eventually_ge_atTop 10),hh.eventually_lt_const one_pos]
    with i hi hj
  apply slant_tilt hp hw
  · have h₁ : 0 < width p c Γ σ M i := by linarith only [hi]
    rw [loc,place,v,Real.exp_neg,Real.exp_log h₁,← one_div,div_le_div_iff₀ h₁ (by norm_num)]
    exact show _ ≤ 1*width p c Γ σ M i by linarith only [hi]
  rcases sq_eq_one_iff.mp hs with h|h <;> simpa [h] using hj.le

namespace Trip
variable (e : Trip l p c Γ σ K ω j x d g)
include e

theorem negligible :
    ∀ᶠ i in l, Ew (-0.01) (d i).T ≤ ω*(unit (p i) (c i)*v ((d i).r 0))^2 := by
  filter_upwards [e.passage,(e.long.decay (by norm_num : (0:ℝ)<0.01) 2).eventually_lt_const
    e.toGate.pos] with i hi hj
  change Real.exp (2*length (unit (p i) (c i)) (d i).r-0.01*(d i).T) < ω at hj
  rw [Ew,← div_le_iff₀ (pow_pos (mul_pos hi.scale.pos (vp _)) 2)]
  apply le_trans _ hj.le
  apply le_of_eq
  rw [← Real.exp_log (pow_pos (mul_pos hi.scale.pos (vp _)) 2),← Real.exp_sub,
    Real.log_pow,Real.log_mul hi.scale.pos.ne' (vp _).ne',v,Real.log_exp,length]
  congr 1; push_cast; ring

theorem offset_zero : Tendsto (fun i => offset (cfg p c σ i) (x i)) l (𝓝 0) := by
  have hh := e.long.start.add (e.long.start.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  apply abs_bound_zero hh
  filter_upwards [e.slide] with i hi
  rw [abs_of_nonneg (off_nn _ _),← hi.first]
  have hv := hi.flight.basic.pieces ((d i).r 0)
  exact add_le_add hv.1 hv.2.1

end Trip

end DH5.Line.Lane
end
