module

public import Solution.LineLimit
public import Solution.Effects

/-! ### Angular and logarithmic velocities above the marked equilibrium -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

theorem R_eq {p : Params} {c : ℝ} (hd : D p c ≠ 0) :
    R p c = -(1+h p c)^2-p.ε^2 := by
  rw [R,S,h_eq hd]
  field_simp
  unfold M
  ring

namespace Sky

def k (p : Params) (c : ℝ) := 1 - A p c
def quad (p : Params) (c s : ℝ) := k p c*s^2 + B p c*s - C p c
def lin (p : Params) (c s : ℝ) := (s+1+h p c)^2+p.ε^2
def diff (p : Params) (c : ℝ) := -(B p c)^2-4*k p c*C p c
def center (p : Params) (c : ℝ) := -B p c/(2*k p c)
def den (p : Params) (c s r : ℝ) := lin p c s + Real.exp r * quad p c s
def num (p : Params) (c s r : ℝ) := -s-h p c-s*Real.exp r
def F (p : Params) (c s r : ℝ) := num p c s r / den p c s r
def rate (p : Params) (c s r : ℝ) := (den p c s r)⁻¹
def point (p : Params) (c s r : ℝ) := lift p c (-s*Real.exp r-h p c,1+Real.exp r)

variable {p : Params} {c : ℝ} (g : GSimple p c)
include g

theorem pos : 0 < k p c := by
  have hd := g.2.2.2.2
  have he : k p c * D p c = Chart.gp p c := by
    rw [k,A,sub_mul,div_mul_cancel₀ _ hd.ne',D,Chart.deriv_G]; ring
  exact pos_of_mul_pos_left (he.symm ▸ g.2.1 : 0 < k p c*D p c) hd.le

theorem strict : 0 < diff p c := by
  have hp := g.2.2.2.1
  rw [G_second,Chart.deriv_G] at hp
  rw [diff,k,gap g.2.2.2.2.ne']
  exact mul_pos (sq_pos_of_pos (div_pos (Chart.M_pos _ _) g.2.2.2.2)) hp

theorem complete (s : ℝ) :
    quad p c s = k p c*(s-center p c)^2+diff p c/(4*k p c) := by
  have hk := pos g
  rw [quad,center,diff]
  field_simp
  ring

theorem positive (s : ℝ) : 0 < quad p c s := by
  rw [complete g]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (pos g).le (sq_nonneg _))
    (div_pos (strict g) (mul_pos (by norm_num) (pos g)))

omit g in
theorem nonneg (p : Params) (c s : ℝ) : 0 ≤ lin p c s := by unfold lin; positivity

theorem speed (s r : ℝ) : 0 < den p c s r :=
  add_pos_of_nonneg_of_pos (nonneg _ _ _) (mul_pos (Real.exp_pos _) (positive g _))

theorem coordinates (s r : ℝ) :
    x p c (point p c s r) = -s*Real.exp r-h p c ∧ y p c (point p c s r) = 1+Real.exp r := by
  have he := project_lift g.2.2.2.2.ne' (-s*Real.exp r-h p c,1+Real.exp r)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem velocity (s r : ℝ) :
    dx p c (point p c s r) = -Real.exp r * (den p c s r+s*num p c s r) ∧
    dy p c (point p c s r) = Real.exp r * num p c s r := by
  have hd := g.2.2.2.2.ne'
  rw [eq_aux hd g.1,dy_eq hd,g.1,(coordinates g s r).1,(coordinates g s r).2,R_eq hd]
  unfold den quad k lin num
  constructor <;> ring

end Sky

end DH5.Line
end
