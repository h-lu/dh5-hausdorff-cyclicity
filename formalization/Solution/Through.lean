module

public import Solution.MiddleLimits

/-! ### From the upper cut to the positive edge of the middle interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Track

structure IncomingData (p : ℕ → Params) (C : ℕ → Orbit) (b t : ℕ → ℝ)
    (d : ℕ → Shot) (z : ℕ → ℝ → ℝ) : Prop where
  bad : Bad p C
  right : Finite.Right p C b
  top : ∀ᶠ i in atTop, Upper.Passage (p i) (C i) (b i) (d i)
  leg : ∀ᶠ i in atTop, Finite.Leg (p i) (C i) (b i) (z i)
  speed : Tendsto (fun i => deriv (z i ∘ Finite.slope) (b i)) atTop (𝓝 (Real.exp 65))
  curve : Tendsto (fun i => bend (z i ∘ Finite.slope) (b i)) atTop (𝓝 4)
  edge : Tendsto t atTop (𝓝 0)
  ratio : Tendsto (fun i => μ (p i)/t i) atTop (𝓝 0)
  bounds : ∀ᶠ i in atTop, Center (p i) (C i) (t i) (G (p i) (Upper.r (d i)))

variable {p : ℕ → Params} {C : ℕ → Orbit} {b t : ℕ → ℝ}
  {d : ℕ → Shot} {z : ℕ → ℝ → ℝ}

theorem Bad.incoming (h : Bad p C) : ∃ b t d z, IncomingData p C b t d z := by
  obtain ⟨b,hb⟩ := Finite.choose h.toSequence
  obtain ⟨d,hd⟩ := Upper.passages h.toSequence hb.limit
  obtain ⟨z,hz,h₁,h₂⟩ := hb.legs
  obtain ⟨t,ht,hu,hc⟩ := h.middle hb.limit hd
  exact ⟨b,t,d,z,h,hb,hd,hz,h₁,h₂,ht,hu,hc⟩

namespace IncomingData
variable (h : IncomingData p C b t d z)
include h

theorem slope : Tendsto (fun i => Upper.r (d i)) atTop (𝓝 1) :=
  Upper.slope_limit h.bad.toSequence h.right.limit h.top

theorem cubic : Tendsto (fun i => G (p i) (Upper.r (d i))) atTop (𝓝 0) :=
  Upper.cubic_limit h.bad.toSequence h.slope

theorem positive : ∀ᶠ i in atTop, 0 < G (p i) (Upper.r (d i)) :=
  (entry h.bad.toSequence h.right.limit h.top one_pos).mono fun _ hi => hi.1 _ le_rfl

theorem limits :
    Tendsto (fun i => step (through (p i) (C i) (b i) (t i) (d i)) (b i)/
      G (p i) (Upper.r (d i))) atTop (𝓝 1) ∧
    Tendsto (fun i => (changeRate (through (p i) (C i) (b i) (t i) (d i)) (b i) -
      deriv (Upper.B (p i)) (d i).pos)/G (p i) (Upper.r (d i))) atTop (𝓝 0) := by
  obtain ⟨hs,hr⟩ := Upper.flight_limits h.bad.toSequence h.right.limit h.top
  obtain ⟨_,hm,h₁,h₂⟩ := Center.limits h.bad.toSequence h.cubic h.bounds
  have hv : Tendsto (fun i => deriv (Upper.B (p i)) (d i).pos) atTop (𝓝 0) := by
    apply absolute_zero
    intro ε he
    have hw := Upper.pos_limit h.bad.toSequence h.right.limit h.top
    filter_upwards [Upper.small_deriv h.bad.toSequence he,
      hw.eventually_const_lt (by norm_num : (-2:ℝ) < -1),
      hw.eventually_lt_const (by norm_num : (-1:ℝ)<1)] with i hi hj hk
    exact hi _ ⟨hj.le,hk.le⟩
  have hj := ((h.top.and h.bounds).and (h.positive.and (hs.eventually_const_lt zero_lt_one))).mono
    fun i hi => through_jet (h.bad.orbit i) hi.1.1 hi.1.2.pos
      ((div_pos_iff_of_pos_right hi.2.1).mp hi.2.2).ne'
  have ha := hs.mul hm
  have hb := ((hr.sub h₂).mul hm).add (hv.mul h₁)
  norm_num only [mul_one,sub_zero,mul_zero,add_zero] at ha hb
  constructor
  · apply ha.congr'
    filter_upwards [hj] with i hi
    simp only [hi.1,div_mul_eq_mul_div]
  apply hb.congr'
  filter_upwards [hj] with i hi
  simp only [hi.2]; ring

end IncomingData

end DH5.Infinity
end
