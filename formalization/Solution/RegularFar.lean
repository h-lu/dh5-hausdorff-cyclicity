module

public import Solution.RegularMake

/-! ### Unbounded right launches force the regular time contradiction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}

theorem far_jets (e : Along p Γ c) (hm : 4 ≤ M) :
    ∀ᶠ i in atTop, vel (rise p c M) (loc p c Γ 1 M) i ≤ 1+0.001*v (loc p c Γ 1 M i) ∧
      |curv (rise p c M) (loc p c Γ 1 M) i| ≤ v (loc p c Γ 1 M i) := by
  obtain ⟨δ,hδ,hh⟩ := e.right_pos hm
  have he := e.up_close hm
  have hb := he.second.abs
  rw [abs_zero] at hb
  filter_upwards [hh,he.first.eventually_lt_const (by norm_num : (0:ℝ)<0.001),
    hb.eventually_lt_const zero_lt_one] with i hi hj hk
  have hp : 0 < width p c Γ 1 M i := hδ.trans_le hi
  have hv : v (loc p c Γ 1 M i) = (width p c Γ 1 M i)⁻¹ := by
    rw [v,Real.exp_neg,loc,place,Real.exp_log hp]
  rw [hv,← div_eq_mul_inv]
  rw [abs_mul,abs_of_pos hp] at hk
  constructor
  · rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ hp,mul_comm]
    exact hj.le
  rw [← one_div,le_div_iff₀ hp,mul_comm]
  exact hk.le

theorem far (s : Core.Series l p c Γ 0 1 0 z k) (hh : High p Γ)
    (hw : ∀ᶠ i in l, ¬ Good (p i) (c i) (Γ i))
    (hm : 1000000 ≤ M) (hp : M⁻¹ ≤ cap)
    (hr : Tendsto (width p c Γ 1 M) l atTop) : False := by
  obtain ⟨t,g,hg⟩ := far_trip s.seq s.le hm (le_refl 1000000) hr
  have h₄ : 4 ≤ M := by linarith only [hm]
  have hu := (s.seq.roof h₄).filter_mono s.le
  obtain ⟨hd,hb⟩ := s.seq.up_plain h₄
  have ha := hd.log one_ne_zero
  rw [Real.log_one] at ha
  have hc := hb.abs
  rw [abs_zero] at hc
  obtain ⟨d,f,hf⟩ := make (u := rise p c M) s hh hw hm (le_refl 1000000) le_rfl
    hg hu (Eventually.of_forall fun _ => le_rfl) (by
      apply Eventually.filter_mono s.le
      filter_upwards [hd.eventually_const_lt zero_lt_one,
        hd.eventually_lt_const one_lt_two,ha.eventually_const_lt neg_one_lt_zero,
        hc.eventually_lt_const zero_lt_one] with i ha hb hc hd
      exact ⟨ha,hb.le,by simpa only [sub_self,zero_mul,zero_sub] using hc.le,hd.le⟩)
  obtain ⟨y,Y,D,E,e⟩ := hf.complete hp
    (tilt_far s.seq s.le (by norm_num) hf.wp hp hr)
  exact e.impossible (e.far_end (Real.tendsto_log_atTop.comp hr)
    ((far_jets s.seq h₄).filter_mono s.le))

end DH5.Line.Regular
end
