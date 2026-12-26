module

public import Solution.ReferenceCoeffs

/-! ### Comparison along the regular right branch -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart Infinity

def stiff (p : Params) (c : ℝ) (v : ℝ → ℝ) (s : ℝ) := K p c s (v s)
def a (C : Orbit) (u : Cuts) := Upper.W C u.b
def α (u : Cuts) := Finite.slope u.b
def d (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) := u.b-high p c (a C u)

structure Reference (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) : Prop where
  joined : Joined p C u
  root : LSimple p c
  c_range : c ∈ Icc (1/2:ℝ) 2
  j_range : J p c ∈ Icc (1/2:ℝ) 2
  inv : u.b ∈ Icc (-2:ℝ) (-1)
  height : a C u ≤ 1/1000000000
  size : Bottom.size p ≤ a C u ^ 4
  speed : F p (α u) (U C (α u)) < 0
  input : low p c (-Bottom.a) ∈ Bottom.inputs
  normal : ∀ t ∈ Icc (-Bottom.a) Bottom.a, 1/2 ≤ N p c t

theorem reference {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ} {u : ℕ → Cuts}
    (h : Series p C u) (hc : Tendsto c atTop (𝓝 1)) (hl : ∀ᶠ i in atTop, LSimple (p i) (c i)) :
    ∀ᶠ i in atTop, Reference (p i) (c i) (C i) (u i) := by
  have hi := h.data.right
  have hj := J_lim hi.seq hc
  filter_upwards [h.joined,hl,hi.bounded,hi.height.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/1000000000),low_lim hi.seq hc,
    hc.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    hc.eventually_lt_const (by norm_num : (1:ℝ)<2),
    hj.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    hj.eventually_lt_const (by norm_num : (1:ℝ)<2),
    hi.signal.1.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)]
    with i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  refine ⟨h₁,h₂,⟨h₆.le,h₇.le⟩,⟨h₈.le,h₉.le⟩,h₃.1,h₄.le,h₃.2,?_,h₅.1,h₅.2⟩
  have hn := h₃.1.2.trans_lt (by norm_num : (-1:ℝ)<0)
  rw [Scalar.departure,Finite.ray_d,← Finite.attach h₁.orbit hn] at h₁₀
  unfold α
  simp only [comp_apply] at h₁₀ h₄
  linarith only [h₁₀,h₄]

variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} {v : ℝ → ℝ} {x : ℝ}

theorem stiffness (g : Graph p v) (c : ℝ) : Continuous (stiff p c v) := by
  have hv := g.continuous
  apply Continuous.div _ _ g.ne <;> simp only [m₁,Q,den,M,G] <;> fun_prop

theorem distance_ode (h : LSimple p c) (g : Graph p v) (s : ℝ) :
    HasDerivAt (offset p c v)
      (stiff p c v s * offset p c v s + J p c*G p c/den p s (v s)) s := by
  rw [offset,stiff,← ode h (g.ne _)]
  convert! (g.ode s).sub (((hasDerivAt_id' s).const_sub c).const_mul (J p c)) using 1
  ring

namespace Reference
variable (e : Reference p c C u)
include e

theorem pos : 0 < c := (by norm_num : (0:ℝ)<1/2).trans_le e.c_range.1
theorem abs_c : |c| ≤ 2 := (abs_of_pos e.pos).le.trans e.c_range.2
theorem ha : 0 < a C u := Upper.pos e.joined.orbit.2 u.b
theorem hj : 0 < J p c := J_pos e.root
theorem neg : u.b < 0 := e.inv.2.trans_lt (by norm_num)

theorem range : α u ∈ Icc (1/2:ℝ) 1 := by
  rw [α,Finite.slope,← inv_neg,mem_Icc,le_inv_comm₀ (by norm_num) (neg_pos.mpr e.neg),
    inv_le_comm₀ (neg_pos.mpr e.neg) one_pos]
  norm_num; exact ⟨by linarith only [e.inv.1],by linarith only [e.inv.2]⟩

theorem attach : U C (α u) = a C u * α u := Finite.attach e.joined.orbit e.neg

theorem endpoint : offset p c (U C) (α u) = J p c*c*α u*d p c C u := by
  rw [offset,e.attach,d,high,base,α,Finite.slope]
  have hc := e.pos
  have hj := e.hj
  have hb := e.neg.ne
  field_simp; ring

theorem d_pos : 0 < d p c C u := by
  have hh := above e.root e.joined.orbit (α u)
  rw [e.endpoint] at hh
  exact pos_of_mul_pos_right hh (mul_nonneg (mul_nonneg e.hj.le e.pos.le)
    ((by norm_num : (0:ℝ)≤1/2).trans e.range.1))

theorem lower (hx : x ∈ Icc (-64) (α u)) : a C u /2 ≤ U C x := by
  have hh := (Chart.upper e.joined.orbit) (α u) x
  rw [e.attach] at hh
  have hs := mul_nonneg_of_nonpos_of_nonpos e.speed.le (sub_nonpos.mpr hx.2)
  linarith only [hh,hs,mul_le_mul_of_nonneg_left e.range.1 e.ha.le]

end Reference

end DH5.Guide
end
