module

public import Solution.CoreWeighted

/-! ### Turning of the slope on the two sides of a saddle -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

def turn (s : Data) (z : ℝ → ℝ) (t : ℝ) := z t+(t-vp s z t)*k s z t
def ramp (s : Data) (z : ℝ → ℝ) (t : ℝ) := t+k s z t
def side (s : Data) (z : ℝ → ℝ) (t σ : ℝ) := σ*vp s z t+v s z t+turn s z t

variable {s : Data} {z j m : ℝ → ℝ} {x y t : ℝ}

namespace Arc
variable (e : Arc s z x y)
include e

theorem mono : MonotoneOn (k s z) (Icc x y) := by
  intro r hr t ht h
  rcases h.eq_or_lt with h'|h'
  · exact h' ▸ le_rfl
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h')
  unfold k
  linarith only [e.convex _ hr _ ht,e.convex _ ht _ hr]

theorem turn_nonneg (ht : t ∈ Icc x y) : 0 ≤ turn s z t := by
  by_contra! h
  have hd := (e.k_d ht).neg
  have hp : 0 < -(turn s z t/v s z t) := neg_pos.mpr (div_neg_of_neg_of_pos h (e.speed _ ht))
  rcases ht.2.eq_or_lt with he|he
  · have hx := e.span.trans_eq he.symm
    obtain ⟨r,hh,hr⟩ := ((before_pos hd hp).and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT hx))).exists
    exact (neg_lt_neg_iff.mp hh).not_ge
      (e.mono ⟨hr.1.le,hr.2.le.trans ht.2⟩ ht hr.2.le)
  obtain ⟨r,hh,hr⟩ := ((after_pos hd hp).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT he))).exists
  exact (neg_lt_neg_iff.mp hh).not_ge (e.mono ht ⟨ht.1.trans hr.1.le,hr.2.le⟩ hr.1.le)

theorem ramp_d (ht : t ∈ Icc x y) :
    HasDerivAt (ramp s z) (1+turn s z t/v s z t) t := (hasDerivAt_id' t).add (e.k_d ht)

theorem continuous_k : ContinuousOn (k s z) (Icc x y) :=
  fun _ ht => (e.k_d ht).continuousAt.continuousWithinAt

theorem side_d (ht : t ∈ Icc x y) {σ : ℝ} (hs : σ^2 = 1) :
    HasDerivAt (fun r => σ*v s z r * Real.exp (σ*ramp s z r))
      (side s z t σ*Real.exp (σ*ramp s z t)) t := by
  convert! ((e.v_d ht).const_mul σ).mul ((e.ramp_d ht).const_mul σ).exp using 1
  have hv : 0 < v s z t := e.speed _ ht
  unfold side
  field_simp
  linear_combination -(v s z t+turn s z t)*hs

theorem log_d (ht : t ∈ Icc x y) (σ : ℝ) :
    HasDerivAt (fun r => σ*Real.log (v s z r)+ramp s z r)
      (side s z t σ/v s z t) t := by
  have hv : 0 < v s z t := e.speed _ ht
  convert! (((e.v_d ht).log hv.ne').const_mul σ).add (e.ramp_d ht) using 1
  unfold side
  field_simp
  ring

end Arc

namespace Shape
variable {b a H : ℝ} {Z L : ℝ → ℝ} (e : Shape b a H Z L)
include e

theorem at_saddle (hs : Saddle b a H) : Z (a/b) = 0 := by
  let t := a/b
  have he : ∀ᶠ r in 𝓝[<] t, Z t+L t*(r-t) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have ha : r < a/b := hr
    exact (e.tangent _ r).trans_eq (e.zero hs.2.2
      (sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hs.1).mp ha)))
  apply le_antisymm _ (e.nonneg _)
  have ht : Tendsto id (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := ((ht.sub_const t).const_mul (L t)).const_add (Z t)
  rw [sub_self,mul_zero,add_zero] at hu
  exact le_of_tendsto hu he

theorem branch (hs : Saddle b a H) (r : ℝ) :
    r < a/b → L r = 0 := by
  intro hr
  have hd : 0 < a-b*r := sub_pos.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hs.1).mp hr)
  have hh := e.identity r
  rw [e.zero hs.2.2 hd,hs.2.2,mul_zero,add_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right hd.ne'

theorem leave (hs : Saddle b a H) (r : ℝ) (hr : a/b < r) : b < L r := by
  have ht := e.tangent r (a/b)
  rw [e.at_saddle hs] at ht
  have hv : 0 < a-b*r+Z r := (e.drift r).lt_of_ne fun he =>
    hr.ne (e.saddle_stop hs he.symm).1.symm
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hr).le
  linarith only [div_mul_cancel₀ a hs.1.ne',ht,hv]

end Shape

end DH5.Line.Core
end
