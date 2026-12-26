module

public import Solution.UpperReference

/-! ### Transport of the normal displacement to the projected right coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Track
open Upper (height error)

def Ht (C : Orbit) (u : Cuts) := height (a C u)
def Time (C : Orbit) (u : Cuts) := Upper.T C u.b

structure Ready (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) : Prop extends Reference p c C u where
  slim : width C u ≤ 1/100000
  field : ∀ t ∈ Icc 0 (Time C u), Coeff p c (u.top.x t) (u.top.y t) (Ht C u t)
    (Track.decay (width C u) t)

namespace Reference
variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} (r : Reference p c C u)
include r

theorem x {t} (ht : t ∈ Icc 0 (Time C u)) : |u.top.x t| ≤ 2 := by
  have hh := (r.joined.front.arc.coord t ht).1
  exact abs_le.mpr ⟨r.inv.1.trans hh.1,hh.2.trans (by norm_num)⟩

theorem width_pos : 0 < width C u :=
  mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr r.ha))

theorem width_sq : width C u^2 = 16*error C u.b := by
  rw [width,mul_pow,Real.sq_sqrt (show 0 ≤ error C u.b from (Real.sqrt_pos.mpr r.ha).le)]
  norm_num

theorem height_le {t} (ht : 0 ≤ t) :
    |Ht C u t| ≤ width C u ^ 2 * Real.exp (-t/4) := by
  rw [Ht,abs_of_pos (Upper.height_pos r.ha _),Upper.height,r.width_sq]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith only [ht])) (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  change a C u ≤ 16*Real.sqrt (a C u)
  have hh : a C u ≤ Real.sqrt (a C u) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [r.height,r.ha])
  linarith only [hh,r.ha]

theorem model {t} (ht : t ∈ Icc 0 (Time C u)) :
    Upper.B p (u.top.y t) = R p c (u.top.y t) 0*(u.top.y t-limitPoint p c)+
      G p c*Y p c (u.top.y t) 0 := by
  have tr := r.joined.front.transit
  have he : u.top.y (Time C u) = 1 := tr.last.trans r.joined.front.arc.terminal
  have hs : u.top.y 0 < u.top.y (Time C u) := by
    rw [he]; exact r.joined.estimate.location.2.trans (by norm_num)
  have hh := tr.range hs _ ht
  unfold Time at he
  rw [he] at hh
  have hf := (r.joined.estimate.bounds _ hh).1.1
  exact top_zero r.root r.pos (by linarith only [hf])

end Reference

theorem ready {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ} {u : ℕ → Cuts}
    (h : Series p C u) (hc : Tendsto c atTop (𝓝 1)) (hl : ∀ᶠ i in atTop, LSimple (p i) (c i)) :
    ∀ᶠ i in atTop, Ready (p i) (c i) (C i) (u i) := by
  have hr := reference h hc hl
  have hw := width_lim h
  suffices ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (Time (C i) (u i)),
      Coeff (p i) (c i) ((u i).top.x t) ((u i).top.y t) (Ht (C i) (u i) t)
        (Track.decay (width (C i) (u i)) t) by
    filter_upwards [hr,hw.eventually_lt_const (by norm_num : (0:ℝ)<1/100000),this] with i hi hj hk
    exact ⟨hi,hj.le,hk⟩
  apply along_choices (P := fun i t => t ∈ Icc 0 (Time (C i) (u i)))
  intro l ht hs
  have hh := (ht.eventually hr).and hs
  have hx := hh.mono fun _ hi => hi.1.x hi.2
  obtain ⟨z,hz⟩ := finite_limit (f := fun v : ℕ × ℝ => (u v.1).top.x v.2) hx
  apply coeff_lim (p := p ∘ Prod.fst) (r := fun v => Real.exp (-v.2/4))
    (w := fun v => Ht (C v.1) (u v.1) v.2) (y := fun v => (u v.1).top.y v.2)
    ((Upper.pack_limit h.data.bad.toSequence).comp ht) (hc.comp ht)
    hz (le_of_tendsto hz.abs hx) (hw.comp ht)
  filter_upwards [hh] with v hv
  obtain ⟨r,hi⟩ := hv
  refine ⟨r.width_pos.le,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (by linarith only [hi.1]),?_,r.height_le hi.1⟩
  simp only [comp_apply,r.width_sq]
  exact r.joined.front.transit.near _ hi

end DH5.Guide
end
