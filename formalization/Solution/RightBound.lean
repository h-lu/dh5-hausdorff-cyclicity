module

public import Solution.RightReference

/-! ### A bound at the right cut in terms of the field defect -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide.Reference

open Chart Infinity

variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {x : ℝ} (e : Reference p c C u)
include e

theorem span (hx : x ∈ Icc (-64) (α u)) : |x| ≤ 64 :=
  abs_le.mpr ⟨hx.1,hx.2.trans (e.range.2.trans (by norm_num))⟩

theorem small : 300000*Bottom.size p ≤ a C u / 16 := by
  have hh := pow_le_pow_left₀ e.ha.le e.height 3
  linarith only [e.size,mul_le_mul_of_nonneg_left hh e.ha.le,e.ha]

theorem den_lb (hx : x ∈ Icc (-64) (α u)) : a C u /4 ≤ den p x (U C x) := by
  have hh := (neg_le_abs _).trans (polynomial (p := p) e.abs_c (e.span hx)).2
  rw [den]
  linarith only [e.small,e.lower hx,e.ha,hh,le_mul_of_one_le_left (pos_U e.joined.orbit.2 x).le (M_ge p x)]

theorem contract (hx : x ∈ Icc (-64) (α u)) : stiff p c (U C) x ≤ -(1/8) := by
  have hu := pos_U e.joined.orbit.2 x
  have hm := e.joined.outlet.field.eps
  have h₁ : 3/4 ≤ m₁ p x := by
    unfold m₁
    linarith only [mul_le_mul_of_nonneg_left (hx.2.trans e.range.2) (sq_nonneg p.ε),hm]
  have h₂ : M p x ≤ 2 := by
    have ht := pow_le_pow_left₀ (abs_nonneg x) (e.span hx) 2
    rw [sq_abs] at ht
    unfold M
    linarith only [mul_le_mul hm ht (sq_nonneg x) (by norm_num)]
  obtain ⟨hh,hg⟩ := polynomial (p := p) e.abs_c (e.span hx)
  rw [stiff,K,div_le_iff₀ (den_U e.joined.orbit _),den]
  linarith only [e.lower hx,e.small,hu,mul_le_mul_of_nonneg_right h₁ hu.le,
    mul_le_mul_of_nonneg_right h₂ hu.le,(le_abs_self _).trans hh,(le_abs_self _).trans hg,
    Bottom.size_nonneg p]

theorem forward :
    offset p c (U C) (α u) ≤ offset p c (U C) (-64)+64*|G p c|/a C u := by
  let v := offset p c (U C)
  let b := v (-64)+64*|G p c|/a C u
  have hv : 0 < v (-64) := above e.root e.joined.orbit _
  have hd := distance_ode e.root (graph_U e.joined.orbit)
  have ha := e.ha
  apply sub_nonpos.mp
  apply upper_at_end (f := fun s => v s - b) (by linarith only [e.range.1] : -64 ≤ α u)
    (fun t _ => ((hd t).sub_const b).continuousAt.continuousWithinAt)
  · unfold b
    exact sub_nonpos.mpr (le_add_of_nonneg_right (by positivity))
  intro t ht hp
  have hi := Ioc_subset_Icc_self ht
  refine ⟨_,(hd t).sub_const b,?_⟩
  have hh : J p c*G p c/den p t (U C t) ≤ 8*|G p c|/a C u := by
    rw [div_le_div_iff₀ (den_U e.joined.orbit _) ha]
    linarith only [mul_le_mul_of_nonneg_left (e.den_lb hi) (abs_nonneg (G p c)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self (G p c)) e.hj.le) ha.le,
      mul_le_mul_of_nonneg_right e.j_range.2 (mul_nonneg (abs_nonneg (G p c)) ha.le)]
  have hu : 0 < v t := above e.root e.joined.orbit _
  change 0 < v t - (v (-64)+64*|G p c|/a C u) at hp
  change stiff p c (U C) t * v t + _ < 0
  rw [mul_div_assoc 8] at hh
  rw [mul_div_assoc] at hp
  linarith only [hh,hp,hv,mul_le_mul_of_nonneg_right (e.contract hi) hu.le]

theorem low_bound (hb : Bottom.Gate p) (hi : Bottom.W C (-Bottom.a) ∈ Bottom.inputs) :
    offset p c (U C) (-64) ≤ 64*(Bottom.factor p+8*|G p c|) := by
  have hh := Bottom.difference hb e.input hi
  have hh' : |Bottom.W C (-Bottom.a)-low p c (-Bottom.a)| ≤ 1 := by
    have he := e.input
    norm_num [Bottom.inputs,Bottom.a] at he hi ⊢
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2,hi.1,hi.2]
  have hx := hh.trans (mul_le_of_le_one_right
    (show 0 ≤ Bottom.factor p by unfold Bottom.factor; positivity) hh')
  have hl := low_error e.root hb e.j_range.2 e.normal e.input
  rw [Bottom.marked_T e.joined.orbit,Bottom.U_eq e.joined.orbit Bottom.a_pos] at hx
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add ((le_abs_self _).trans hx) ((le_abs_self _).trans hl)) (by norm_num : (0:ℝ) ≤ 64))
  norm_num [Bottom.a,offset,base,low]
  exact le_of_eq (by ring)

theorem end_bound (hb : Bottom.Gate p) (hi : Bottom.W C (-Bottom.a) ∈ Bottom.inputs) :
    d p c C u ≤ 512*Bottom.factor p+5000*|G p c|/a C u := by
  have hx := e.forward
  rw [e.endpoint] at hx
  have hy := mul_le_mul (mul_le_mul e.j_range.1 e.c_range.1 (by norm_num) e.hj.le)
    e.range.1 (by norm_num) (mul_nonneg e.hj.le e.pos.le)
  have hw : |G p c| ≤ |G p c|/a C u := le_div_self (abs_nonneg _) e.ha (e.height.trans (by norm_num))
  rw [mul_div_assoc] at hx ⊢
  linarith only [hx,e.low_bound hb hi,mul_le_mul_of_nonneg_right hy e.d_pos.le,
    hw,abs_nonneg (G p c)]

end DH5.Guide.Reference
end
