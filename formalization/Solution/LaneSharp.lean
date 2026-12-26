module

public import Solution.LaneLog

/-! ### Asymptotically exact rate of contraction on the way to a saddle -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {p : Params} {c σ K x : ℝ} {Γ : Orbit} {d : Shot} {j g : ℝ → ℝ}

theorem Slide.unnormalized (e : Slide p c σ K Γ j x d g)
    (hf : 1 ≤ factor (unit p c) d) (hc : |logD g x+d.T| ≤ d.T/100)
    {B J E : ℝ} {U : ℝ → ℝ} (hJ : 1 ≤ J) (hh : Budget (coeff p c σ) d.T d.r d.w U)
    (hB : 100 ≤ B) (hn : |turn (coeff p c σ) j d| ≤ 100) (hb : |deriv j x| ≤ 1)
    (hs : 1 ≤ B*speed (coeff p c σ) d)
    (hR : 11/J*d.T+(20+4*J)*cost d U ≤ E) (he : 0 ≤ E) :
    |bend g x| ≤ (14*B+100*d.T)*((2+J^2)*Real.exp E) := by
  obtain ⟨a,b,n,f,h,h₁,h₂⟩ := e.jets
  rw [h₂,← e.first]
  apply h.bend_energy hJ hh (by linarith only [hB]) _ _ hs _ hR he
  · rw [h.v₀]; exact hn.trans hB
  · rw [h.y₀,e.first]; exact hb
  have ht : -deriv g x ≤ 1 := by
    rw [← Real.log_le_log_iff (neg_pos.mpr e.neg) one_pos,Real.log_one]
    unfold logD at hc
    linarith only [(abs_le.mp hc).2,h.duration]
  rw [h₁,← e.first,← mul_neg] at ht
  exact (le_mul_of_one_le_left (neg_nonneg.mpr h.neg.le) hf).trans ht

namespace Trip
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}
variable (e : Trip l p c Γ (-1) K ω j x d g) (s : Core.Series l p c Γ b a H z k)
    (hs : 0 < a-b*(-K)+z (-K))
    (hS : Core.Saddle b a H)
include e s hS

theorem toll_bound {η : ℝ} (hp : 0 < η) :
    ∀ᶠ i in l, ∃ U, Budget (cfg p c (-1) i) (d i).T (d i).r (d i).w U ∧
      cost (d i) U ≤ η*(d i).T := by
  have hh := s.lH.abs.const_mul 100
  rw [hS.2.2,abs_zero,mul_zero] at hh
  have hq := s.seq.lim.quad.abs.mono_left s.le
  rw [abs_zero] at hq
  have hk : 1 ≤ K := by linarith only [e.wide]
  have ht := e.long.dominance
  filter_upwards [hh.eventually_lt s.la hS.2.1,s.la.eventually_const_lt hS.2.1,
    s.lb.eventually_const_lt hS.1,hq.eventually_lt_const (by positivity : 0 < η/9),
    ht.eventually_lt_const (by positivity : 0 < η/6),
    e.long.time.eventually (eventually_ge_atTop (3/η)),e.slide] with i hi ha hb hq' hr hv he
  have hu := he.scale.pos
  change 3/η ≤ (d i).T at hv
  change length (unit (p i) (c i)) (d i).r / (d i).T < η/6 at hr
  have h₁ : 0 ≤ (cfg p c (-1) i).d :=
    ((div_pos_iff_of_pos_right hu).mp hb).le.trans_eq (by simp [cfg,coeff])
  have h₂ : 0 ≤ (cfg p c (-1) i).j := ((div_pos_iff_of_pos_right (pow_pos hu 2)).mp ha).le
  have h₃ : 100*|(cfg p c (-1) i).h|/unit (p i) (c i)^3 ≤
      (cfg p c (-1) i).j/unit (p i) (c i)^2 := by
    simpa [cfg,coeff,Core.cfg,Core.data,abs_div,abs_of_pos hu,mul_div_assoc]
      using hi.le
  refine ⟨_,he.flight.signed_budget h₁ h₂ h₃,(he.flight.toll_cost hk he.finish).trans ?_⟩
  change 3*|Line.A (p i) (c i)| * (d i).T+2*length (unit (p i) (c i)) (d i).r+1 ≤ _
  linarith only [(div_le_iff₀ hp).mp hv,(div_lt_iff₀ he.arc.duration).mp hr,
    mul_le_mul_of_nonneg_right hq'.le he.arc.duration.le]

include hs

theorem sharp {η : ℝ} (hp : 0 < η) :
    ∀ᶠ i in l, |logD (g i) (x i)+(d i).T| ≤ η*(d i).T := by
  obtain ⟨B,_,hB⟩ := e.logs s (by simpa using hs)
  filter_upwards [hB,e.toll_bound s hS (by positivity : 0 < η/104),
    e.long.time.eventually (eventually_ge_atTop (2*B/η))] with i hi hj ht
  obtain ⟨U,h₁,h₂⟩ := hj
  change 2*B/η ≤ (d i).T at ht
  linarith only [hi U h₁,h₂,(div_le_iff₀ hp).mp ht]

end Trip

end DH5.Line.Lane
end
