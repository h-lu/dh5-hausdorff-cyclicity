module

public import Solution.EndBounds

/-! ### Uniform control of the size of the transformed cubic -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity.Joined

open Chart Exterior

variable {p : Params} {C : Orbit} {u : Cuts} (e : Joined p C u)
include e

theorem variation : G p u.r - G p u.l ≤ 8*u.w^6*(u.r-u.l) := by
  obtain ⟨x,hx,hg⟩ := exists_deriv_eq_slope (G p) e.order
    (by unfold G; fun_prop) (by unfold G; fun_prop)
  rw [deriv_G,eq_div_iff (sub_pos.mpr e.order).ne'] at hg
  have hv := (le_abs_self _).trans (e.absolute (Ioo_subset_Icc_self hx)).2
  have hs := mul_le_mul_of_nonneg_left (hx.2.le.trans e.range.2)
    (show 0 ≤ 4*u.w^6 by positivity)
  exact hg.symm.le.trans (mul_le_mul_of_nonneg_right (by linarith only [hv,hs])
    (sub_nonneg.mpr e.order.le))

theorem relative :
    -G p u.l ≤ 128*u.w^6*(u.r-u.l)*u.l^2 := by
  rcases le_total u.l (1/4) with hh|hh
  · have ha := (neg_le_abs _).trans (e.absolute (left_mem_Icc.mpr e.order.le)).1
    have hb : 3 ≤ 128*(u.r-u.l) := by linarith only [hh,e.range.1]
    linarith only [ha,mul_le_mul_of_nonneg_right hb (show 0 ≤ u.w^6*u.l^2 by positivity)]
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh 2)
    (mul_nonneg (by positivity : 0 ≤ u.w^6) (sub_nonneg.mpr e.order.le))
  linarith only [hc,e.variation,e.sharp]

theorem prefactor : 128*(row p u.l u.r).K ≤ pref p u.l u.r := by
  let k := Exterior.h p u.l u.r
  let Δ := u.r-u.l
  let η := u.w^6
  have hk : 0 < k := e.ends.hp
  have hl : k < 1 := e.ends.hs
  have hd : 0 < Δ := sub_pos.mpr e.order
  have he : 0 < η := e.precision.1
  have ha : -G p u.l ≤ 8192*η*Δ*k^2 := by
    have hh := pow_le_pow_left₀ e.pos.le (show u.l ≤ 8*k by linarith only [e.weights.1]) 2
    have hj : -G p u.l ≤ 128*η*Δ*u.l^2 := e.relative
    linarith only [hj,mul_le_mul_of_nonneg_left hh (mul_nonneg he.le hd.le)]
  have hb : G p u.r ≤ 8*η*Δ := by
    unfold η Δ; linarith only [e.variation,e.far]
  have hr : |gp p u.r| ≤ 8*η := by
    have hh := (e.absolute (right_mem_Icc.mpr e.order.le)).2
    unfold η; linarith only [hh,mul_le_mul_of_nonneg_left e.range.2 (sq_nonneg (u.w^3))]
  have hs : |gp p u.l| ≤ 32*η*k := by
    have hh : |gp p u.l| ≤ 4*η*u.l := (e.absolute (left_mem_Icc.mpr e.order.le)).2
    have hj : u.l/8 ≤ k := e.weights.1
    linarith only [hh,mul_le_mul_of_nonneg_left hj he.le]
  have hc : |(row p u.l u.r).c| ≤ 32*η*Δ*k^2 := by
    change |k^2*(Δ*gp p u.r-3*G p u.r)| ≤ _
    rw [abs_mul,abs_of_pos (sq_pos_of_pos hk)]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)) ?_
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos e.sharp,abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hd.le (sq_nonneg k)),
      mul_le_mul_of_nonneg_left hb (sq_nonneg k)]
  have hd' : |(row p u.l u.r).d| ≤ 24608*η*Δ*k^2 := by
    change |k*(Δ*gp p u.l+3*G p u.l)| ≤ _
    rw [abs_mul,abs_of_pos hk]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hk.le) ?_
    rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_neg (e.left _ le_rfl),abs_of_pos (by norm_num : (0:ℝ)<3)]
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg hk.le hd.le),ha,
      mul_le_of_le_one_left e.far.le hl.le]
  have hk' : (row p u.l u.r).K ≤ 32832*η*Δ*k^2 := by
    rw [Row.K,show (row p u.l u.r).a = -G p u.l from rfl]
    linarith only [ha,hc,hd']
  have hu : 128*32832*η ≤ L₀ p u.r := by
    have hh : η ≤ 1/1000000000000 := e.precision.2
    linarith only [hh,(e.linear (right_mem_Icc.mpr e.order.le)).1,e.range.1]
  change _ ≤ Δ * L₀ p u.r*k^2
  linarith only [hk',mul_le_mul_of_nonneg_right hu (mul_nonneg hd.le (sq_nonneg k))]

end DH5.Infinity.Joined
end
