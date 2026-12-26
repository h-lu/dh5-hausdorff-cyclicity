module

public import Solution.SaddleUniform

/-! ### Uniform inequalities on a saddle passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

def boundSum (s : Data) (z : ℝ → ℝ) (t : ℝ) :=
  |k s z t| + |ramp s z t| + |vp s z t| + |d s z t| + |v s z t|

structure Window (s : Data) (z : ℝ → ℝ) (x y r K : ℝ) : Prop extends Arc s z x y where
  large : 2 ≤ K
  center : r ∈ Icc x y
  left : 1/K ≤ v s z x
  right : 1/K ≤ v s z y
  positiveK : 1/K ≤ k s z r
  coef : |s.B| ≤ 1
  size : ∀ t ∈ Icc x y, boundSum s z t ≤ K
  horiz : ∀ t ∈ Icc x y, u s z t ≤ 0
  vert : ∀ t ∈ Icc x y, w s z t ∈ Icc (1/2:ℝ) 2
  div : ∀ t ∈ Icc x y, 2*s.p+s.B*k s z t+1 ∈ Icc (0:ℝ) 2
  before : ∀ t ∈ Icc x r, 1/K ≤ side s z t (-1)
  after : ∀ t ∈ Icc r y, 1/K ≤ side s z t 1

namespace Crossing
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c r : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H x y : ℝ} {z g : ℝ → ℝ} (e : Crossing l p c Γ b a H z g x y r)
include e

theorem bounds :
    ∃ K > 0, ∀ᶠ i in l, ∀ t ∈ Icc x y, boundSum (cfg p c i) (curve p c Γ i) t ≤ K := by
  apply bounded
  intro U t _ hn ht
  obtain ⟨q,hq⟩ := e.seq.slope_limit (hn.mono_right e.le) ht
  have hd := e.divg hn ht
  have hv := (hd.sub ht).add ((e.vertical hn ht).mul hq)
  apply not_tendsto_atTop_of_tendsto_nhds
  simpa only [Dv,add_sub_cancel_right,comp_apply] using!
    ((((hq.abs.add (ht.add hq).abs).add hv.abs).add hd.abs).add (e.speed hn ht).abs)

theorem conditions :
    ∀ᶠ i in l, ∀ t ∈ Icc x y, u (cfg p c i) (curve p c Γ i) t ≤ 0 ∧
      w (cfg p c i) (curve p c Γ i) t ∈ Icc (1/2:ℝ) 2 ∧
      2*(cfg p c i).p+(cfg p c i).B*grad p c Γ i t+1 ∈ Icc (0:ℝ) 2 := by
  apply uniform
  intro U t _ hn ht
  have hl := hn.mono_right e.le
  obtain ⟨q,hq⟩ := e.seq.slope_limit hl ht
  have hw := e.vertical hn ht
  have hu := (e.divg hn ht).sub ht
  have hd := (((e.seq.lim.quad.comp hl).const_mul 2).add
    ((e.seq.Bsmall.comp hl).mul hq)).add_const 1
  rw [mul_zero,zero_mul,zero_add,zero_add] at hd
  filter_upwards [hu.eventually_lt_const (by linarith only [e.saddle.1] : t-b-t < 0),
    hw.eventually_const_lt (by norm_num : (1:ℝ)/2<1),hw.eventually_lt_const one_lt_two,
    hd.eventually_const_lt one_pos,hd.eventually_lt_const one_lt_two] with j hi hj hk hl' hm
  exact ⟨by simpa only [Dv,add_sub_cancel_right] using! hi.le,⟨hj.le,hk.le⟩,hl'.le,hm.le⟩

theorem window :
    ∃ K, ∀ᶠ i in l, Window (cfg p c i) (curve p c Γ i) x y (r i) K := by
  obtain ⟨M,_,hm⟩ := e.bounds
  obtain ⟨δ,hδ,hb⟩ := e.guard (by norm_num : (-1:ℝ)^2 = 1)
  obtain ⟨η,hη,ha⟩ := e.guard (by norm_num : (1:ℝ)^2 = 1)
  let L := (a-b*x+z x)/2
  let R := (a-b*y+z y)/2
  have hl := e.endpoint e.left.ne
  have hr := e.endpoint e.right.ne'
  have he := lt_min (lt_min hδ hη) (lt_min (half_pos hl) (lt_min (half_pos hr) e.saddle.1))
  let K := max (max 2 M) (1/min (min δ η) (min L (min R b)))
  have hk : 1/K ≤ min (min δ η) (min L (min R b)) := by
    rw [one_div]
    exact inv_le_comm₀ (lt_max_of_lt_left (lt_max_of_lt_left (by norm_num))) he |>.mpr
      (by rw [← one_div]; exact le_max_right _ _)
  obtain ⟨hk₁,hk₂⟩ := le_min_iff.mp hk
  obtain ⟨hd,hh⟩ := le_min_iff.mp hk₁
  obtain ⟨hx,hh'⟩ := le_min_iff.mp hk₂
  obtain ⟨hy,h₀⟩ := le_min_iff.mp hh'
  refine ⟨K,?_⟩
  filter_upwards [hm,hb,ha,e.hit,e.extent x y,e.conditions,(e.speed_at x).eventually_const_lt
    (half_lt_self hl),(e.speed_at y).eventually_const_lt (half_lt_self hr),
    ((e.seq.Bsmall.abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1)).filter_mono e.le)]
    with i hi h₁ h₂ ht hu hv hl' hr' hc
  refine ⟨arc e.span hu,le_max_of_le_left (le_max_left _ _),ht.1,hx.trans hl'.le,hy.trans hr'.le,
    h₀.trans_eq ht.2.symm,hc.le,fun t h => (hi t h).trans (le_max_of_le_left (le_max_right _ _)),
    fun t h => (hv t h).1,fun t h => (hv t h).2.1,fun t h => (hv t h).2.2,?_,?_⟩
  · exact fun t h => hd.trans (h₁ t ⟨h.1,h.2.trans ht.1.2⟩ (by linarith only [h.2]))
  exact fun t h => hh.trans (h₂ t ⟨ht.1.1.trans h.1,h.2⟩ (by linarith only [h.1]))

end Crossing

end DH5.Line.Core
end
