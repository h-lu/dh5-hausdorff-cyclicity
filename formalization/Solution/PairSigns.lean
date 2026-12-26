module

public import Solution.PairForms

/-! ### Strict positivity of the two paired cubics -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior.Ends

variable {p : Params} {l r z : ℝ} (e : Ends p l r)
include e

theorem hom_pos {x y : ℝ} (hr : 0 ≤ y-r*x) (hl : 0 < y-l*x) :
    0 < homG p x y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [horizontal p _ hx.ne]
    have hn : y/x ≤ l := (div_le_iff_of_neg hx).mpr (by linarith only [hl])
    exact mul_pos_of_neg_of_neg (by linarith only [pow_pos (neg_pos.mpr hx) 3]) (e.left _ hn)
  · simp only [mul_zero,sub_zero] at hl
    rw [show homG p 0 y = p.δ*y^3 by unfold homG; ring]
    exact mul_pos e.delta (pow_pos hl _)
  rw [horizontal p _ hx.ne']
  exact mul_pos (pow_pos hx 3) (e.right _ ((le_div_iff₀ hx).mpr (by linarith only [hr])))

theorem q_pos (hz : 0 ≤ z) : 0 < (row p l r).q z := by
  rw [hom]
  exact e.hom_pos (by linarith only [mul_nonneg (sub_nonneg.mpr e.order.le) hz])
    (by linarith only [mul_pos e.hp (sub_pos.mpr e.order)])

theorem rev_pos (hz : 0 ≤ z) : 0 < (row p l r).rev z := by
  rcases hz.eq_or_lt with rfl|hp
  · simpa [row,Row.rev] using! neg_pos.mpr (e.left _ le_rfl)
  rw [rev_hom]
  exact e.hom_pos (by linarith only [e.order])
    (by linarith only [mul_pos (mul_pos e.hp hp) (sub_pos.mpr e.order)])

theorem high (hz : z ≤ cut p l r) : 0 < h p l r*r-l*z := by
  have hh : 0 < 1+l := by have := e.pos; positivity
  rw [cut,le_div_iff₀ hh] at hz
  apply pos_of_mul_pos_left _ hh.le
  linarith only [mul_le_mul_of_nonneg_left hz e.pos.le,mul_pos e.hp (sub_pos.mpr e.order)]

theorem low (hz : cut p l r ≤ z) : h p l r-z < 0 := sub_neg.mpr (e.split.1.trans_le hz)

theorem last (hz : z ≤ 1) : h p l r*z-1 < 0 :=
  sub_neg.mpr ((mul_le_of_le_one_right e.hp.le hz).trans_lt e.hs)

theorem A_pos : 0 < (row p l r).a := neg_pos.mpr (e.left _ le_rfl)
theorem B_pos : 0 < (row p l r).b := mul_pos (e.right _ le_rfl) (pow_pos e.hp _)
theorem K_pos : 0 < (row p l r).K := by
  unfold Row.K; have := e.A_pos; positivity

theorem vert_start : vert p l r 0 = -r⁻¹ := by
  have h₁ := e.hp
  have h₂ := e.r_pos
  unfold vert; field_simp; ring

theorem vert_last : vert p l r (cut p l r) = 1 := by
  rw [vert,div_eq_iff (e.high le_rfl).ne',one_mul,cut]
  have hh : 0 < 1+l := by have := e.pos; positivity
  field_simp; ring

theorem side_start : side p l r (cut p l r) = -1 := by
  rw [side,div_eq_iff (e.low le_rfl).ne,cut]
  have hh : 0 < 1+l := by have := e.pos; positivity
  field_simp; ring

end DH5.Exterior.Ends
end
