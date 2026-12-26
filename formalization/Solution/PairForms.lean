module

public import Solution.Closure

/-! ### Homogeneous formulas for the two exterior branches -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior

open Chart

structure Row where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Row.q (v : Row) (z : ℝ) := v.b+v.c*z+v.d*z^2+v.a*z^3
def Row.rev (v : Row) (z : ℝ) := v.a+v.d*z+v.c*z^2+v.b*z^3
def Row.K (v : Row) := v.a+|v.c|+|v.d|
def Row.paired (v : Row) (z : ℝ) := (1-z)/v.q z - (1-z)/v.rev z
def Row.Strict (v : Row) := 3*(v.a-v.b) < v.c-v.d

def h (p : Params) (l r : ℝ) := L₀ p l/L₀ p r
def row (p : Params) (l r : ℝ) : Row :=
  ⟨-G p l, G p r * h p l r ^ 3, h p l r ^ 2 * ((r-l)*gp p r-3*G p r),
    h p l r * ((r-l)*gp p l+3*G p l)⟩

def pref (p : Params) (l r : ℝ) := (r-l)*L₀ p r*h p l r^2
def cut (p : Params) (l r : ℝ) := h p l r*(1+r)/(1+l)
def vert (p : Params) (l r z : ℝ) := (z-h p l r)/(h p l r*r-l*z)
def side (p : Params) (l r z : ℝ) := (h p l r*r-l*z)/(h p l r-z)
def back (p : Params) (l r z : ℝ) := (h p l r*r*z-l)/(h p l r*z-1)

structure Ends (p : Params) (l r : ℝ) : Prop where
  pos : 0 < l
  order : l < r
  delta : 0 < p.δ
  sign : 0 < L₀ p l
  slope_pos : 0 < slope p
  shift : p.a₁/3 < slope p
  left : ∀ s ≤ l, G p s < 0
  right : ∀ s ≥ r, 0 < G p s

theorem hom (p : Params) (l r z : ℝ) :
    (row p l r).q z = homG p (h p l r-z) (h p l r*r-l*z) := by
  dsimp [row,Row.q,homG,G,gp]
  ring

theorem rev_hom (p : Params) (l r z : ℝ) :
    (row p l r).rev z = homG p (h p l r*z-1) (h p l r*r*z-l) := by
  dsimp [row,Row.rev,homG,G,gp]
  ring

theorem horizontal (p : Params) (y : ℝ) {x : ℝ} (hx : x ≠ 0) :
    homG p x y = x^3*G p (y/x) := by
  unfold homG G; field_simp; ring

theorem upright (p : Params) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    homG p x y = y^3*Bottom.g p (-x/y) := by
  unfold homG Bottom.g; field_simp; ring

namespace Ends
variable {p : Params} {l r : ℝ} (e : Ends p l r)
include e

theorem r_pos : 0 < r := e.pos.trans e.order
theorem linear : L₀ p l < L₀ p r := by
  unfold L₀; exact add_lt_add_left (mul_lt_mul_of_pos_left e.order e.slope_pos) _
theorem sign' : 0 < L₀ p r := e.sign.trans e.linear
theorem hp : 0 < h p l r := div_pos e.sign e.sign'
theorem hs : h p l r < 1 := (div_lt_one e.sign').mpr e.linear
theorem pref_pos : 0 < pref p l r := mul_pos
  (mul_pos (sub_pos.mpr e.order) e.sign') (sq_pos_of_pos e.hp)
theorem weights : h p l r * L₀ p r = L₀ p l := div_mul_cancel₀ _ e.sign'.ne'

theorem split : h p l r < cut p l r ∧ cut p l r < 1 := by
  have hl := e.pos
  have hp := e.hp
  rw [cut,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),h]
  constructor
  · exact mul_lt_mul_of_pos_left (by linarith only [e.order]) hp
  rw [div_mul_eq_mul_div,div_lt_iff₀ e.sign']
  unfold L₀
  linarith only [mul_pos (sub_pos.mpr e.order) (sub_pos.mpr e.shift)]

end Ends

end DH5.Exterior
end
