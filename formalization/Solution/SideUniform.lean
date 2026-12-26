module

public import Solution.SideFine

/-! ### Uniform secant coefficients along the outgoing orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Chart Track

def size (u : Cuts) := 8*Real.sqrt (Real.sqrt u.w)
def T (C : Orbit) (u : Cuts) := Left.T C u.t u.s
def Vt (C : Orbit) (u : Cuts) := Upper.height (V C u.s)
def X (u : Cuts) (t : ℝ) := Real.exp (u.out.x t)
def Z (u : Cuts) (t : ℝ) := Real.exp (u.out.y t)
def Btm (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (t : ℝ) :=
  Fine (M₀ p c (X u t) (Vt C u t)) (M₀ p c (Z u t) 0)
    (M₁ p c (X u t) (Vt C u t)) (M₁ p c (Z u t) 0)
    (Track.decay (size u) t)

variable {p : Params} {C : Orbit} {u : Cuts} {t : ℝ}

theorem size_sq (u : Cuts) : size u^2 = 64*Real.sqrt u.w := by
  rw [size,mul_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  norm_num

theorem X_le (h : Joined p C u) (ht : t ∈ Icc 0 (T C u)) : X u t ≤ 2 :=
  (h.exit.arc.data t ht).1.2.trans h.outlet.upper

theorem estimates (h : Joined p C u) (ht : t ∈ Icc 0 (T C u)) :
    |Real.exp (u.out.y t-u.out.x t) - 1| ≤ size u^2*Real.exp (-t/4) ∧
    |Left.offset (V C u.s) t (u.out.x t)| ≤ size u^2*Real.exp (-t/4) := by
  have he := h.exit.transit.near _ ht
  have hh := he.trans (decay_le (by positivity) ht.1)
  have hs : u.w ≤ Real.sqrt u.w :=
    Real.le_sqrt_of_sq_le (sq_le h.outlet.pos.le (h.outlet.small.trans (by norm_num)))
  rw [size_sq]
  refine ⟨(Real.abs_exp_sub_one_le (hh.trans (by linarith only [h.exit.small]))).trans ?_,?_⟩
  · unfold Track.decay at he
    linarith only [he,mul_nonneg (Real.sqrt_nonneg u.w) (Real.exp_pos (-t/4)).le]
  exact (Left.offset_bound h.outlet h.exit.arc ht).trans
    (mul_le_mul (by linarith only [hs,h.outlet.pos])
      (Real.exp_le_exp.mpr (by linarith only [ht.1])) (Real.exp_pos _).le (by positivity))

theorem size_lim {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts} (h : Series p C u) :
    Tendsto (fun i => size (u i)) atTop (𝓝 0) := by
  have hh := h.small.sqrt.sqrt.const_mul 8
  rw [Real.sqrt_zero,Real.sqrt_zero,mul_zero] at hh
  exact hh

theorem side_uniform {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ} {u : ℕ → Cuts}
    (h : Series p C u) (hc : Tendsto c atTop (𝓝 1)) :
    ∀ᶠ i in atTop, G (p i) (c i) = 0 → ∀ t ∈ Icc 0 (T (C i) (u i)), Btm (p i) (c i) (C i) (u i) t := by
  suffices ∀ᶠ i in atTop, ∀ t, G (p i) (c i) = 0 ∧ t ∈ Icc 0 (T (C i) (u i)) →
      Btm (p i) (c i) (C i) (u i) t from this.mono fun _ hi he _ ht => hi _ ⟨he,ht⟩
  apply along_choices
  intro l ht hs
  let x := fun v : ℕ × ℝ => X (u v.1) v.2
  let r := fun v : ℕ × ℝ => Real.exp ((u v.1).out.y v.2-(u v.1).out.x v.2)
  let w := fun v : ℕ × ℝ => Left.offset (V (C v.1) (u v.1).s) v.2 ((u v.1).out.x v.2)
  have hh := (ht.eventually h.joined).and hs
  obtain ⟨a,ha⟩ := finite_limit (f := x) (K := 2) (hh.mono fun v hi =>
    (abs_of_pos (Real.exp_pos _)).le.trans (X_le hi.1 hi.2.2))
  have hk := ((h.small.comp ht).pow 6)
  rw [zero_pow (by decide)] at hk
  have hb := hh.mono fun v hi => hi.1.outlet.size (u := x v)
    ⟨(hi.1.exit.arc.data _ hi.2.2).1.1,(X_le hi.1 hi.2.2).trans (by norm_num)⟩
  have h₀ := abs_bound_zero hk (hb.mono fun _ hi => hi.1)
  have h₁ := abs_bound_zero hk (hb.mono fun _ hi => hi.2.1)
  have hp := (Upper.pack_limit h.data.bad.toSequence).comp ht
  have hv := hp.fst_nhds.prodMk_nhds (h₀.prodMk_nhds (h₁.prodMk_nhds hp.snd_nhds.snd_nhds.snd_nhds))
  have hd := side_fine (p := p ∘ Prod.fst) (r := r) (w := w)
    (t := fun v => Real.exp (-v.2/4)) hp hv (hc.comp ht) ha ((size_lim h).comp ht)
    (hh.mono fun v hi => ⟨hi.2.1,Real.exp_pos _,by simp only [comp_apply,size]; positivity,
      (Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith only [hi.2.2.1]),
      estimates hi.1 hi.2.2⟩)
  filter_upwards [hd] with v hi
  have h₁ : x v*r v = Z (u v.1) v.2 := by
    unfold x r X Z; rw [← Real.exp_add,add_sub_cancel]
  have h₂ : x v ^ 2*w v = Vt (C v.1) (u v.1) v.2 := by
    unfold x w Vt X Left.offset; field_simp
  rw [h₁,h₂] at hi
  exact hi

end DH5.Guide
end
