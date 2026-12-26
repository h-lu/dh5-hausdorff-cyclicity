module

public import Solution.RegularPair

/-! ### Exponential smallness of the forcing on both sides -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}

theorem weak_forcing {σ ω : ℝ} (e : Trip l p c Γ σ K ω j x d f) :
    ∀ᶠ i in l, -(cfg p c σ i).h/scale p c i^3 ≤ Real.exp (-(99/100*(d i).T)) := by
  have hK := e.long.scale
  filter_upwards [e.passage,e.long.time.eventually (eventually_ge_atTop 1),
    (e.long.decay (by norm_num : (0:ℝ)<1/100) 2).eventually_lt_const
      (inv_pos.mpr (mul_pos (by norm_num : (0:ℝ)<4) hK))] with i hi ht hd
  apply (hi.flight.forcing hi.finish hK ht).trans
  rw [← div_le_one (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
  rw [show 2*length (unit (p i) (c i)) (d i).r-(d i).T- -(99/100*(d i).T) =
    2*length (unit (p i) (c i)) (d i).r-1/100*(d i).T by ring]
  exact (mul_le_mul_of_nonneg_left hd.le (mul_pos (by norm_num) hK).le).trans_eq
    (mul_inv_cancel₀ (mul_pos (by norm_num) hK).ne')

namespace Pair
variable (e : Pair l p c Γ z k K M B j x d t f g u)
include e

theorem forcing : ∀ᶠ i in l, |h (p i) (c i)| / scale p c i^3 ≤ Real.exp (-(9/10*(d i).T)) ∧
    |h (p i) (c i)| / scale p c i^3 ≤ Real.exp (-(9/10*(t i).T)) := by
  filter_upwards [weak_forcing e.L,weak_forcing e.R,e.coarse,e.wrong,e.L.passage,e.R.passage]
    with i hl hr ht hw hd he
  simp only [cfg,coeff,neg_neg,one_mul,neg_one_mul] at hl hr
  rcases lt_or_ge (h (p i) (c i)) 0 with hh|hh
  · have hn : multiplier p Γ i = 1 := by
      by_contra ha
      exact hw ⟨hh,fun he => (ha he).elim⟩
    rw [abs_of_neg hh]
    constructor <;> apply hl.trans <;> rw [Real.exp_le_exp] <;>
      linarith only [hd.arc.duration,ht.2 hn,he.arc.duration]
  rw [abs_of_nonneg hh]
  constructor <;> apply hr.trans <;> rw [Real.exp_le_exp] <;>
    linarith only [ht.1,hd.arc.duration,he.arc.duration]

theorem start : ∀ᶠ i in l, (d i).r 0 = left p c Γ M i ∧ (t i).r 0 = x i :=
  (e.L.slide.and e.R.slide).mono fun _ hi => ⟨hi.1.first,hi.2.first⟩

theorem separation : Tendsto (fun i => (d i).r 0-(t i).r 0) l atTop :=
  e.gap.congr' (e.start.mono fun _ hi => by simp only [hi.1,hi.2])

theorem launch : Tendsto (fun i => Real.exp ((d i).r 0)) l atTop := by
  have ht := (e.seq.enormous (by linarith only [e.large] : 4 ≤ M)).mono_left e.le
  apply ht.congr'
  filter_upwards [e.start,ht.eventually (eventually_gt_atTop 0)] with i hi hj
  rw [hi.1,left,inward,loc,place,Real.exp_log hj]

end Pair

end DH5.Line.Regular
end
