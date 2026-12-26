module

public import Solution.FiniteBounds

/-! ### Logarithmic derivative of the full finite part -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity.Series

open Chart

variable {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts} {z m : ℕ → ℝ → ℝ}
  (h : Series p C u)
include h

theorem along_bend (hz : ∀ᶠ i in atTop, OutLeg (p i) (C i) (u i) (z i)) :
    Tendsto (fun i => bend (along (z i)) (u i).X - (2+(u i).s)) atTop (𝓝 0) := by
  obtain ⟨hd,he⟩ := h.pulse_lim
  obtain ⟨ha,hb⟩ := h.jet_lim
  have hh := ((((he.div hd one_ne_zero).sub ha).add (hd.mul hb)).sub_const 1)
  norm_num at hh
  apply hh.congr'
  filter_upwards [h.joined,hz] with i hi hj
  have hp : 0 < pulse (p i) (C i) (u i) (u i).s := hi.outlet.sign
  have hs := hi.outlet.s_pos
  rw [(hj.jets hi).2]
  field_simp
  ring

theorem finite_bend (hm : ∀ᶠ i in atTop, Middle (p i) (C i) (u i) (z i) (m i)) :
    Tendsto (fun i => bend (m i) (u i).X - (2+(u i).s)) atTop (𝓝 0) := by
  have ha := h.along_bend (hm.mono fun _ hi => hi.leg.leg)
  have ht : Tendsto (fun i => deriv (m i) (u i).X) atTop (𝓝 0) := by
    apply abs_bound_zero (Bottom.factor_zero h.data.bad.toSequence)
    filter_upwards [hm] with i hi
    rw [abs_of_neg hi.neg]
    linarith only [hi.tiny,hi.neg]
  have hb : Tendsto (fun i => bend (Bottom.cross (p i)) (left (C i) 64) *
      deriv (along (z i)) (u i).X) atTop (𝓝 0) := by
    have hh := (((Bottom.size_zero h.data.bad.toSequence).const_mul
      (96*(2/Bottom.a^2))).div_const 64).mul_const 64
    rw [mul_zero,zero_div,zero_mul] at hh
    apply abs_bound_zero hh
    filter_upwards [hm] with i hi
    rw [abs_mul,abs_of_pos hi.slope.1]
    exact mul_le_mul hi.cross.2.2 hi.bound hi.slope.1.le
      ((abs_nonneg _).trans hi.cross.2.2)
  have hc : Tendsto (fun i => bend (u i).lower (u i).b) atTop (𝓝 4) := h.data.curve
  have hh := (ha.add hb).sub (hc.mul ht)
  norm_num at hh
  apply hh.congr'
  filter_upwards [hm] with i hi
  rw [hi.leg.second]; ring

theorem nearby : Tendsto (fun i => (u i).l / (u i).s) atTop (𝓝 1) := by
  have hh := h.small.sqrt.const_mul 16
  norm_num at hh
  have hk := (abs_bound_zero hh (h.joined.mono fun _ hi => hi.exit.near)).rexp
  rw [Real.exp_zero] at hk
  apply hk.congr'
  filter_upwards [h.joined] with i hi
  rw [Real.exp_sub,Real.exp_log hi.outlet.s_pos]
  rfl

end DH5.Infinity.Series
end
