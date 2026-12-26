module

public import Solution.Nonregular

/-! ### The defect and the neutral bend for all nonlinear central limits -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}

theorem Vertical.good {B : ℝ} (e : Vertical l p c Γ b a H z k K M B d g) :
    GoodAlong l p c Γ := by
  obtain ⟨δ,hδ,hq⟩ := e.steep (neg_neg_of_pos e.kp) e.kp e.dest (fun _ => e.over) e.large_gain
  have hp : 0 < δ/4 := by positivity
  have ht := Real.tendsto_exp_atTop.comp (e.trip.long.time.const_mul_atTop hp)
  filter_upwards [e.defect,e.comparison,e.trip.mild e.toSeries e.source e.saddle hp,
    hq,e.ratio,ht.eventually (eventually_gt_atTop (2*B)),e.trip.slide]
    with i he hc hb hh hr ht' hs
  refine ⟨he,fun hn => hc.2 hn ?_⟩
  let u := δ/4*(d i).T
  have hu : 0 < u := mul_pos hp hs.arc.duration
  have hB := zero_lt_one.trans_le e.large
  change 2*B < Real.exp u at ht'
  have h₁ : Real.exp (u+u) ≤ Real.exp (δ*gainLog p c Γ K i) := by
    rw [Real.exp_le_exp]; unfold u
    linarith only [mul_le_mul_of_nonneg_left hr hδ.le]
  have h₂ : |bend (g i) (inward p c Γ M i)| * B+B < Real.exp (u+u) := by
    rw [Real.exp_add]
    change |bend (g i) (inward p c Γ M i)| ≤ Real.exp u at hb
    linarith only [mul_lt_mul_of_pos_right ht' (Real.exp_pos u),
      le_mul_of_one_le_left hB.le (Real.one_le_exp hu.le),mul_le_mul_of_nonneg_right hb hB.le]
  exact h₂.trans_le (h₁.trans (le_neg.mpr hh))

theorem width_cases (e : Along p Γ c) (hl : ↑l ≤ (atTop : Filter ℕ)) (hm : 4 ≤ M) :
    (∃ R, Tendsto (width p c Γ 1 M) l (𝓝 R)) ∨ Tendsto (width p c Γ 1 M) l atTop := by
  obtain ⟨δ,hδ,hh⟩ := e.right_pos hm
  refine (finite_or_infinite l (width p c Γ 1 M)).imp_right fun ht => ht.congr' ?_
  exact (hh.filter_mono hl).mono fun _ hi => abs_of_pos (hδ.trans_le hi)

theorem Core.Series.nonlinear (s : Core.Series l p c Γ b a H z k) (hh : High p Γ)
    (hr : ¬ Core.Regular b a H) : GoodAlong l p c Γ := by
  rcases width_cases s.seq s.le (by norm_num : (4:ℝ) ≤ 1000000) with ⟨R,hR⟩|hi
  · obtain ⟨N,S,_,he⟩ := Outward.ports s.seq s.le (le_refl 1000000) hR 1000000
    obtain ⟨K,⟨ha,hb,hc⟩,hk,hd,hk'⟩ :=
      ((Outward.vertical_roof s he hr).and ((s.shape.quadratic hr).and
        (s.shape.entry.and ((eventually_gt_atTop (a/b)).and (eventually_ge_atTop 1000000))))).exists
    obtain ⟨d,g,hg⟩ := left_trip s.seq s.le he.large hk'.2
    exact Vertical.good ⟨s,hh,hg,hd,hk.2.2,hk'.1,he.large,hb,hc⟩
  exact (hr ((s.seq.right_far s.le (le_refl 1000000) hi).regular s)).elim

end DH5.Line
end
