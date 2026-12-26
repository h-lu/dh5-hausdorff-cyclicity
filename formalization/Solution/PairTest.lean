module

public import Solution.PairLower

/-! ### A sufficient condition for strict comparison of the exterior integrals -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior

open intervalIntegral

namespace Failure
variable {v : Row} (f : Failure v)
include f

theorem logarithm : Real.log (v.a/v.b) ≤
    2*(Real.log (v.b+v.K*v.stop)-Real.log v.b) := by
  have ha := f.a
  have hb := f.b
  have hk := f.pos
  have he : v.K*v.stop = v.a/8 := by rw [Row.stop]; field_simp
  rw [he,← Real.log_div (by positivity) hb.ne']
  have hh : v.a/v.b ≤ ((v.b+v.a/8)/v.b)^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right f.small ha.le,sq_pos_of_pos hb,mul_pos ha hb]
  have ht := Real.log_le_log (div_pos ha hb) hh
  rw [Real.log_pow] at ht
  norm_num at ht
  exact ht

theorem integral :
    Real.log (v.a/v.b) ≤ 8*v.K * ∫ z in (0:ℝ)..1, v.paired z := by
  have hh := f.range.1
  have he := f.range.2.trans (by norm_num : (1:ℝ)/8 ≤ 1)
  have hb := f.b
  have hk := f.pos
  have hc : ContinuousOn v.paired (Icc (0:ℝ) 1) :=
    (ContinuousOn.div (by fun_prop : ContinuousOn (fun z => 1-z) (Icc (0:ℝ) 1))
      (by unfold Row.q; fun_prop) (fun _ ht => (f.q _ ht.1).ne')).sub
    (ContinuousOn.div (by fun_prop) (by unfold Row.rev; fun_prop)
      (fun _ ht => (f.rev _ ht.1).ne'))
  have hi (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable v.paired MeasureTheory.volume a b :=
    (hc.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hz := hi 0 v.stop le_rfl hh.le he
  have ht := hi v.stop 1 hh.le he le_rfl
  have hl : (∫ z in (0:ℝ)..v.stop, v.paired z) ≤ ∫ z in (0:ℝ)..1, v.paired z := by
    rw [← integral_add_adjacent_intervals hz ht]
    exact le_add_of_nonneg_right (integral_nonneg he (fun _ h => f.nonneg ⟨hh.le.trans h.1,h.2⟩))
  let W := fun z => (1:ℝ)/(4*(v.b+v.K*z))
  have hw : ContinuousOn W (uIcc 0 v.stop) := by
    rw [uIcc_of_le hh.le]
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro z hz'
    have := hz'.1; positivity
  have hd (z) (hz' : z ∈ uIcc 0 v.stop) :
      HasDerivAt (fun t => Real.log (v.b+v.K*t)/(4*v.K)) (W z) z := by
    rw [uIcc_of_le hh.le] at hz'
    have := hz'.1
    convert! ((((hasDerivAt_id' z).const_mul v.K).const_add v.b).log
      (by positivity)).div_const (4*v.K) using 1
    unfold W; field_simp
  have hm := integral_mono_on (f := W) hh.le hw.intervalIntegrable hz (fun _ hx => f.short hx)
  have hn := hm.trans hl
  rw [integral_eq_sub_of_hasDerivAt hd hw.intervalIntegrable,mul_zero,add_zero] at hn
  apply f.logarithm.trans
  rw [← sub_div,div_le_iff₀ (by positivity)] at hn
  linarith only [hn]

end Failure

theorem Ends.strict {p : Params} {l r : ℝ} (e : Ends p l r)
    (hs : 64*(row p l r).b ≤ (row p l r).a)
    (hk : 128*(row p l r).K ≤ pref p l r)
    (hj : J p l r < 16 * Real.log ((row p l r).a/(row p l r).b)) :
    (row p l r).Strict := by
  by_contra hn
  have hf : Failure (row p l r) := ⟨e.A_pos,e.B_pos,hs,fun _ => e.q_pos,fun _ => e.rev_pos,hn⟩
  have hi := integral_nonneg (f := (row p l r).paired) (μ := MeasureTheory.volume) zero_le_one
    (fun _ hz => hf.nonneg hz)
  rw [e.paired] at hj
  linarith only [hj,hf.integral,mul_le_mul_of_nonneg_right hk hi]

end DH5.Exterior
end
