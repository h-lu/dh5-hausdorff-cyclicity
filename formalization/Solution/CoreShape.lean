module

public import Solution.CoreLimit

/-! ### Algebraic restrictions on possible stops of the limiting lower graph -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

structure Shape (b a H : ℝ) (z k : ℝ → ℝ) : Prop where
  bpos : 0 ≤ b
  hpos : 0 ≤ H
  full : max |b| (max |a| |H|) = 1
  nonneg : ∀ t, 0 ≤ z t
  drift : ∀ t, 0 ≤ a-b*t+z t
  tangent : ∀ t r, z t+k t*(r-t) ≤ z r
  identity : ∀ t, k t*(a-b*t+z t) = t*z t+H
  input : ∀ K, 1000000 ≤ K → z (-K) ≤ 2*|H| /K

theorem Series.shape {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} (e : Series l p c Γ b a H z k) : Shape b a H z k :=
  ⟨e.inbound,e.forcing,e.full,e.nonneg,e.drift,e.tangent,e.identity,e.input⟩

def Regular (b a H : ℝ) := b = 0 ∧ a = 1 ∧ H = 0
def Saddle (b a H : ℝ) := 0 < b ∧ 0 < a ∧ H = 0

namespace Shape
variable {b a H : ℝ} {z k : ℝ → ℝ} (e : Shape b a H z k)
include e

theorem bound : b ≤ 1 ∧ |a| ≤ 1 ∧ H ≤ 1 := by
  have h₁ := (le_max_left _ _).trans_eq e.full
  have h₂ := (le_max_right _ _).trans_eq e.full
  exact ⟨(le_abs_self _).trans h₁,(le_max_left _ _).trans h₂,
    (le_abs_self _).trans ((le_max_right _ _).trans h₂)⟩

theorem left (h : H = 0) {t : ℝ} (ht : t ≤ -1000000) : z t = 0 := by
  have hz := e.input (-t) (by linarith only [ht])
  simp only [neg_neg,h,abs_zero,mul_zero,zero_div] at hz
  exact le_antisymm hz (e.nonneg t)

theorem regular (hb : b = 0) (hh : H = 0) : Regular b a H := by
  have ha := (e.drift (-1000000))
  rw [e.left hh le_rfl,hb] at ha
  have hp : 0 ≤ a := by simpa using ha
  have hu := e.full
  rw [hb,hh,abs_zero,abs_of_nonneg hp,max_eq_left hp,max_eq_right hp] at hu
  exact ⟨hb,hu,hh⟩

theorem stop {t : ℝ} (hv : a-b*t+z t = 0) (hd : 0 ≤ t-b) :
    Saddle b a H ∧ t = a/b ∧ z t = 0 := by
  have ht := e.bpos.trans (sub_nonneg.mp hd)
  have he := e.identity t
  rw [hv,mul_zero] at he
  have hh : H = 0 := by linarith only [he,e.hpos,mul_nonneg ht (e.nonneg t)]
  have hb : 0 < b := e.bpos.lt_of_ne (fun h => by
    have ha := (e.regular h.symm hh).2.1
    rw [← h,ha] at hv
    linarith only [hv,e.nonneg t])
  have hp := hb.trans_le (sub_nonneg.mp hd)
  have hz := (mul_eq_zero.mp (show t*z t = 0 by linarith only [he,hh])).resolve_left hp.ne'
  have ha : a = t*b := by linarith only [hz,hv]
  exact ⟨⟨hb,ha.symm ▸ mul_pos hp hb,hh⟩,(eq_div_iff hb.ne').mpr ha.symm,hz⟩

theorem saddle_stop (hs : Saddle b a H) {t : ℝ} (hv : a-b*t+z t = 0) :
    t = a/b ∧ z t = 0 := by
  have ht : 0 < t := pos_of_mul_pos_right
    (show 0 < b*t by linarith only [hs.2.1,hv,e.nonneg t]) hs.1.le
  have he := e.identity t
  rw [hv,mul_zero,hs.2.2,add_zero] at he
  have hz := (mul_eq_zero.mp he.symm).resolve_left ht.ne'
  exact ⟨(eq_div_iff hs.1.ne').mpr (by linarith only [hz,hv]),hz⟩

theorem entry : ∀ᶠ t in atTop, 0 < a-b*(-t)+z (-t) := by
  by_cases hb : 0 < b
  · filter_upwards [eventually_gt_atTop (1/b)] with t ht
    linarith only [(div_lt_iff₀ hb).mp ht,e.nonneg (-t),(abs_le.mp e.bound.2.1).1]
  have hb' := le_antisymm (le_of_not_gt hb) e.bpos
  have ha : 0 ≤ a := by
    have hh : Tendsto (fun x : ℝ => 2*|H|/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hz : Tendsto (fun x => z (-x)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun t => e.nonneg (-t))
        ((eventually_ge_atTop 1000000).mono fun _ ht => e.input _ ht) hh
    have hm := hz.const_add a
    rw [add_zero] at hm
    exact ge_of_tendsto hm (Eventually.of_forall fun t => by simpa [hb'] using e.drift (-t))
  filter_upwards with t
  rcases ha.eq_or_lt with h|h
  · by_contra! hv
    have hz : z (-t) = 0 := by simpa [hb',← h] using le_antisymm hv (e.drift (-t))
    have hh : H = 0 := by simpa [hz,hb',← h,eq_comm] using e.identity (-t)
    linarith only [h,(e.regular hb' hh).2.1]
  rw [hb',zero_mul,sub_zero]
  exact add_pos_of_pos_of_nonneg h (e.nonneg _)

end Shape

end DH5.Line.Core
end
