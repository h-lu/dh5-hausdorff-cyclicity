module

public import Solution.Prefactor

/-! ### Reduction of the cubic comparison to the two transition derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity.Joined

open Chart Exterior

variable {p : Params} {C : Orbit} {u : Cuts} (e : Joined p C u)
include e

theorem paired (hw : Upper.W C u.b ≤ 1) (hj : jump p C u.t ≤ 1)
    (hb : 1024*(row p u.l u.r).b ≤ u.w*u.l*(row p u.l u.r).a) :
    (row p u.l u.r).Strict := by
  let a := (row p u.l u.r).a
  let b := (row p u.l u.r).b
  have ha : 0 < a := e.ends.A_pos
  have hp : 0 < b := e.ends.B_pos
  have hl := e.pos
  have hs := e.outlet.s_pos
  have he := e.outlet.pos
  have hs' : u.w*u.l ≤ 1 := (mul_le_mul e.outlet.small e.upper hl.le
    (by norm_num)).trans (by norm_num)
  have hu : 1024*b ≤ a := hb.trans (mul_le_of_le_one_left ha.le hs')
  have hr : 2 ≤ a/b := (le_div_iff₀ hp).mpr (by linarith only [hu,hp])
  have hk : 1/2 ≤ Real.log (a/b) := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (div_pos ha hp))
    rw [Real.log_inv] at hh
    linarith only [hh,inv_anti₀ (by norm_num) hr]
  have h₁ : -Real.log u.w ≤ Real.log (a/b) := by
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr he)
    rw [le_div_iff₀ hp,inv_mul_le_iff₀ he]
    change 1024*b ≤ u.w*u.l*a at hb
    linarith only [hp,hb,mul_le_mul_of_nonneg_left e.upper (mul_nonneg he.le ha.le)]
  have h₂ : -Real.log u.s ≤ Real.log (a/b) := by
    rw [← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hs)
    rw [le_div_iff₀ hp,inv_mul_le_iff₀ hs]
    have ht : u.w*u.l ≤ 2*u.s := (mul_le_of_le_one_left hl.le
      (e.outlet.small.trans (by norm_num))).trans e.close.2
    change 1024*b ≤ u.w*u.l*a at hb
    linarith only [hp,hb,mul_le_mul_of_nonneg_right ht ha.le]
  have h₃ : Real.log (-G p u.l)-Real.log (G p u.r) ≤ Real.log (a/b) := by
    rw [Real.log_div ha.ne' hp.ne']
    have hh : b ≤ G p u.r := mul_le_of_le_one_right e.sharp.le
      (pow_le_one₀ e.ends.hp.le e.ends.hs.le)
    exact sub_le_sub_left (Real.log_le_log hp hh) _
  have h₄ : Real.log u.r ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos e.ends.r_pos,e.range.2]
  have h₅ := Real.log_nonpos (Upper.pos e.orbit.2 u.b).le hw
  apply e.ends.strict (show 64*b ≤ a by linarith only [hu,hp]) e.prefactor
  rw [closure e,e.outlet.hit,Real.log_mul he.ne' (pow_ne_zero _ hs.ne'),Real.log_pow]
  change _ < 16*Real.log (a/b)
  push_cast
  linarith only [hk,h₁,h₂,h₃,h₄,h₅,hj]

end DH5.Infinity.Joined
end
