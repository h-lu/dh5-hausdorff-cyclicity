module

public import Solution.PairSubs

/-! ### Exact integration on a compact projective parameter interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior

open intervalIntegral

variable {p : Params} {l r : ℝ}

theorem substitution {a b : ℝ} {f g j : ℝ → ℝ} (R Q : ℝ → ℝ)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt f (g t) t) (hg : ContinuousOn g (uIcc a b))
    (hc : Continuous R) (hq : Continuous Q)
    (hn : ∀ t ∈ uIcc a b, Q (f t) ≠ 0)
    (he : ∀ t ∈ uIcc a b, R (f t)/Q (f t) * g t = j t) :
    (∫ t in f a..f b, R t/Q t) = ∫ t in a..b, j t := by
  have hr : ContinuousOn (fun x => R x/Q x) (f '' uIcc a b) :=
    ContinuousOn.div hc.continuousOn hq.continuousOn (by rintro _ ⟨t,ht,rfl⟩; exact hn t ht)
  exact (integral_comp_mul_deriv' hd hg hr).symm.trans (integral_congr he)

namespace Ends
variable (e : Ends p l r)
include e

theorem first :
    (∫ x in -r⁻¹..1, R p x) = pref p l r * ∫ z in (0:ℝ)..cut p l r, (1-z)/(row p l r).q z := by
  have hi := uIcc_of_le (e.hp.trans e.split.1).le
  nth_rw 1 [← e.vert_last]
  rw [← e.vert_start,← integral_const_mul]
  unfold R
  apply substitution _ _ (g := dVert p l r) (fun _ ht => e.vert_d (hi ▸ ht).2)
    _ (by unfold L₁; fun_prop) (by unfold Bottom.g; fun_prop) _ (fun _ ht => e.vert_sub (hi ▸ ht))
  · apply ContinuousOn.div continuousOn_const (by fun_prop)
    exact fun _ ht => pow_ne_zero _ (e.high (hi ▸ ht).2).ne'
  intro t ht
  rw [hi] at ht
  rw [e.vert_g ht]
  exact div_ne_zero (e.q_pos ht.1).ne' (pow_ne_zero _ (e.high ht.2).ne')

theorem second :
    (∫ x in (-1:ℝ)..side p l r 1, F p x) =
      pref p l r * ∫ z in cut p l r..1, (1-z)/(row p l r).q z := by
  have hi := uIcc_of_le e.split.2.le
  rw [← e.side_start,← integral_const_mul]
  unfold F
  apply substitution _ _ (g := dSide p l r) (fun _ ht => e.side_d (hi ▸ ht).1)
    _ (by unfold L₀; fun_prop) (by unfold G; fun_prop) _ (fun _ ht => e.side_sub (hi ▸ ht).1)
  · apply ContinuousOn.div continuousOn_const (by fun_prop)
    exact fun _ ht => pow_ne_zero _ (e.low (hi ▸ ht).1).ne
  intro t ht
  rw [hi] at ht
  rw [e.side_g ht.1]
  exact div_ne_zero (e.q_pos ((e.hp.trans e.split.1).le.trans ht.1)).ne'
    (pow_ne_zero _ (e.low ht.1).ne)

theorem third :
    (∫ x in side p l r 1..l, F p x) =
      -(pref p l r * ∫ z in (0:ℝ)..1, (1-z)/(row p l r).rev z) := by
  have hi := uIcc_of_le (zero_le_one (α := ℝ))
  have hh : (∫ x in back p l r 0..back p l r 1, F p x) =
      pref p l r * ∫ z in (0:ℝ)..1, (1-z)/(row p l r).rev z := by
    rw [← integral_const_mul]
    unfold F
    apply substitution _ _ (g := dBack p l r) (fun _ ht => e.back_d (hi ▸ ht).2)
      _ (by unfold L₀; fun_prop) (by unfold G; fun_prop) _ (fun _ ht => e.back_sub (hi ▸ ht))
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      exact fun _ ht => pow_ne_zero _ (e.last (hi ▸ ht).2).ne
    intro t ht
    rw [hi] at ht
    rw [e.back_g ht.2]
    exact div_ne_zero (e.rev_pos ht.1).ne' (pow_ne_zero _ (e.last ht.2).ne)
  rw [show back p l r 0 = l by simp [back],show back p l r 1 = side p l r 1 by simp [back,side]]
    at hh
  rw [integral_symm,hh]

theorem q_cont : ContinuousOn (fun z => (1-z)/(row p l r).q z) (Icc (0:ℝ) 1) :=
  ContinuousOn.div (by fun_prop) (by unfold Row.q; fun_prop) (fun _ ht => (e.q_pos ht.1).ne')

theorem rev_cont : ContinuousOn (fun z => (1-z)/(row p l r).rev z) (Icc (0:ℝ) 1) :=
  ContinuousOn.div (by fun_prop) (by unfold Row.rev; fun_prop) (fun _ ht => (e.rev_pos ht.1).ne')

theorem paired : J p l r = pref p l r * ∫ z in (0:ℝ)..1, (row p l r).paired z := by
  have hh : side p l r 1 ≤ l := by
    rw [side,div_le_iff_of_neg (e.low e.split.2.le)]
    linarith only [mul_pos e.hp (sub_pos.mpr e.order)]
  have hc : ContinuousOn (F p) (Iic l) :=
    ContinuousOn.div (by unfold L₀; fun_prop) (by unfold G; fun_prop) (fun _ ht => (e.left _ ht).ne)
  have ha : (-1:ℝ) ≤ l := by linarith only [e.pos]
  have hl (a b : ℝ) (h₁ : a ≤ l) (h₂ : b ≤ l) : IntervalIntegrable (F p) MeasureTheory.volume a b :=
    (hc.mono fun _ (ht : _ ∈ uIcc a b) => ht.2.trans (max_le h₁ h₂)).intervalIntegrable
  have hs (a b : ℝ) (h₁ : a ∈ Icc (0:ℝ) 1) (h₂ : b ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun z => (1-z)/(row p l r).q z) MeasureTheory.volume a b :=
    (e.q_cont.mono (uIcc_subset_Icc h₁ h₂)).intervalIntegrable
  have hv : cut p l r ∈ Icc (0:ℝ) 1 := ⟨(e.hp.trans e.split.1).le,e.split.2.le⟩
  have h₀ := left_mem_Icc.mpr (zero_le_one (α := ℝ))
  have h₁ := right_mem_Icc.mpr (zero_le_one (α := ℝ))
  rw [J,e.first,← integral_add_adjacent_intervals (hl _ _ ha hh) (hl _ _ hh le_rfl),
    e.second,e.third]
  simp only [Row.paired]
  rw [integral_sub (hs _ _ h₀ h₁) (e.rev_cont.mono (uIcc_subset_Icc h₀ h₁) |>.intervalIntegrable),
    ← integral_add_adjacent_intervals (hs _ _ h₀ hv) (hs _ _ hv h₁)]
  ring

end Ends

end DH5.Exterior
end
