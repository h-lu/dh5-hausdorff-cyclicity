module

public import Solution.LaneTime

/-! ### Exponential smallness relative to every power of the section ratio -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def length (u : ℝ) (r : ℝ → ℝ) := r 0-Real.log u

namespace Long
variable {l : Filter ℕ} {q : ℕ → Data} {u T : ℕ → ℝ} {r w : ℕ → ℝ → ℝ}
    {K : ℝ} (e : Long l q u T r w K)
include e

theorem distance : Tendsto (fun i => length (u i) (r i)) l atTop := by
  have hh := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨e.start,e.flight.mono fun i hi => (show u i * v (r i 0) ∈ Ioi 0 from
      mul_pos hi.basic.pos (vp _))⟩)
  apply (tendsto_neg_atBot_atTop.comp hh).congr'
  filter_upwards [e.flight] with i hi
  simp only [comp_apply,length]
  rw [Real.log_mul hi.basic.pos.ne' (vp _).ne',v,Real.log_exp]
  ring

theorem finish_eq : ∀ᶠ i in l, u i*v (r i (T i)) = K⁻¹ := by
  filter_upwards [e.flight,e.finish] with i hi hj
  rw [v,Real.exp_neg,hj]
  have := e.scale
  have := hi.basic.pos
  field_simp

theorem estimate {η : ℝ} (hη : 0 < η) :
    ∃ C, ∀ᶠ i in l, length (u i) (r i) ≤ η*T i+C := by
  let d := min (min (η/14) (1/2)) (K⁻¹/2)
  have hd : 0 < d := by have := e.scale; unfold d; positivity
  have ha : d ≤ η/14 := (min_le_left _ _).trans (min_le_left _ _)
  have hb : d ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc : d < K⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.mpr e.scale))
  refine ⟨1-Real.log d,?_⟩
  filter_upwards [e.flight,e.start.eventually_lt_const hd,e.drift.abs.eventually_lt_const
    (by simpa using hd : |(0:ℝ)|<d),e.finish_eq] with i hi h₁ h₂ h₃
  unfold length
  linarith only [hi.travel hd hb h₂.le h₁ (hc.trans_eq h₃.symm),
    mul_le_mul_of_nonneg_right ha hi.duration.le]

theorem time : Tendsto T l atTop := by
  obtain ⟨C,hC⟩ := e.estimate one_pos
  apply tendsto_atTop.2
  intro b
  filter_upwards [hC,e.distance.eventually (eventually_ge_atTop (b+C))] with i hi hh
  linarith only [hi,hh]

theorem dominance : Tendsto (fun i => length (u i) (r i)/T i) l (𝓝 0) := by
  apply absolute_zero
  intro η hη
  obtain ⟨C,hC⟩ := e.estimate (half_pos hη)
  filter_upwards [hC,e.flight,e.distance.eventually (eventually_ge_atTop 0),
    (e.time.const_div_atTop C).eventually_lt_const (half_pos hη)] with i hi he hh ht
  rw [abs_of_nonneg (div_nonneg hh he.duration.le),div_le_iff₀ he.duration]
  linarith only [hi,(div_lt_iff₀ he.duration).mp ht]

theorem decay {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun i => Real.exp (b*length (u i) (r i)-a*T i)) l (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have hs := e.dominance.const_mul b
  rw [mul_zero] at hs
  apply tendsto_atBot.2
  intro x
  filter_upwards [e.flight,hs.eventually_lt_const (half_pos ha),
    e.time.eventually (eventually_ge_atTop (-x/(a/2)))] with i hi hh ht
  rw [← mul_div_assoc,div_lt_iff₀ hi.duration] at hh
  linarith only [hh,(div_le_iff₀ (half_pos ha)).mp ht]

theorem clock {ε : ℕ → ℝ} {a : ℝ} (ha : 0 < a) (hp : ∀ᶠ i in l, 0 < ε i)
    (hh : ∀ᶠ i in l, a ≤ ε i*length (u i) (r i)) :
    Tendsto (fun i => ε i*T i) l atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [e.flight,hp,hh,e.dominance.eventually_lt_const
    (div_pos ha (lt_max_iff.mpr (Or.inr zero_lt_one) : 0 < max b 1))]
    with i hi he hc ht
  rw [div_lt_div_iff₀ hi.duration (zero_lt_one.trans_le (le_max_right _ _))] at ht
  apply (le_max_left b 1).trans
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_right hc (zero_lt_one.trans_le (le_max_right b _)).le,
    mul_lt_mul_of_pos_left ht he]

end Long

end DH5.Line.Lane
end
