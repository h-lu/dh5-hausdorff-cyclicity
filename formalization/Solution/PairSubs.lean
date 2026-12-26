module

public import Solution.PairSigns

/-! ### The three substitutions and their Jacobians -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior.Ends

def dVert (p : Params) (l r z : ℝ) := h p l r*(r-l)/(h p l r*r-l*z)^2
def dSide (p : Params) (l r z : ℝ) := h p l r*(r-l)/(h p l r-z)^2
def dBack (p : Params) (l r z : ℝ) := -(h p l r*(r-l))/(h p l r*z-1)^2

variable {p : Params} {l r z : ℝ} (e : Ends p l r)
include e

theorem vert_d (hz : z ≤ cut p l r) :
    HasDerivAt (vert p l r) (dVert p l r z) z := by
  have ht := hasDerivAt_id' z
  convert! (ht.sub_const (h p l r)).fun_div ((ht.const_mul l).const_sub (h p l r*r))
    (e.high hz).ne' using 1
  unfold dVert; ring

theorem side_d (hz : cut p l r ≤ z) :
    HasDerivAt (side p l r) (dSide p l r z) z := by
  have ht := hasDerivAt_id' z
  convert! ((ht.const_mul l).const_sub (h p l r*r)).fun_div
    (ht.const_sub (h p l r)) (e.low hz).ne using 1
  unfold dSide; ring

theorem back_d (hz : z ≤ 1) :
    HasDerivAt (back p l r) (dBack p l r z) z := by
  have ht := hasDerivAt_id' z
  convert! ((ht.const_mul (h p l r*r)).sub_const l).fun_div
    ((ht.const_mul (h p l r)).sub_const 1) (e.last hz).ne using 1
  unfold dBack; ring

theorem vert_g (hz : z ∈ Icc 0 (cut p l r)) :
    Bottom.g p (vert p l r z) = (row p l r).q z/(h p l r*r-l*z)^3 := by
  rw [hom,upright p _ (e.high hz.2).ne',mul_div_cancel_left₀ _ (pow_ne_zero _ (e.high hz.2).ne'),
    neg_sub,vert]

theorem side_g (hz : cut p l r ≤ z) :
    G p (side p l r z) = (row p l r).q z/(h p l r-z)^3 := by
  rw [hom,horizontal p _ (e.low hz).ne,mul_div_cancel_left₀ _ (pow_ne_zero _ (e.low hz).ne)]
  rfl

theorem back_g (hz : z ≤ 1) :
    G p (back p l r z) = (row p l r).rev z/(h p l r*z-1)^3 := by
  rw [rev_hom,horizontal p _ (e.last hz).ne,mul_div_cancel_left₀ _ (pow_ne_zero _ (e.last hz).ne)]
  rfl

theorem vert_sub (hz : z ∈ Icc 0 (cut p l r)) :
    R p (vert p l r z) * dVert p l r z = pref p l r * ((1-z)/(row p l r).q z) := by
  have hn := (e.high hz.2).ne'
  have hp := e.q_pos hz.1
  have hl : L₁ p (vert p l r z) = h p l r*L₀ p r*(1-z)/(h p l r*r-l*z) := by
    have he := e.weights
    rw [L₁,vert,eq_div_iff hn]
    unfold L₀ at *
    rw [sub_mul,div_mul_eq_mul_div,mul_assoc p.a₁,div_mul_cancel₀ _ hn]
    linear_combination z*he
  rw [R,e.vert_g hz,hl,dVert,pref]
  have hn' : h p l r * r - z * l ≠ 0 := by rwa [mul_comm z]
  field_simp

theorem side_sub (hz : cut p l r ≤ z) :
    F p (side p l r z) * dSide p l r z = pref p l r * ((1-z)/(row p l r).q z) := by
  have hn := (e.low hz).ne
  have hp := e.q_pos ((e.hp.trans e.split.1).le.trans hz)
  rw [F,e.side_g hz,side,dSide,pref]
  have he := e.weights
  unfold L₀ at *
  field_simp
  linear_combination 3*h p l r*(r-l)*z*he

theorem back_sub (hz : z ∈ Icc (0:ℝ) 1) :
    F p (back p l r z) * dBack p l r z = pref p l r * ((1-z)/(row p l r).rev z) := by
  have hn := (e.last hz.2).ne
  have hp := e.rev_pos hz.1
  rw [F,e.back_g hz.2,back,dBack,pref]
  have he := e.weights
  unfold L₀ at *
  field_simp
  linear_combination -3*h p l r*(r-l)*he

end DH5.Exterior.Ends
end
