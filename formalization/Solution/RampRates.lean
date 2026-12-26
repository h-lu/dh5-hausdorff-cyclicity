module

public import Solution.RoofCrossing

/-! ### Transverse contraction rates of the two positive roots -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def root (j c : ℝ) := if j = 1 then c else a
def atRoot (j : ℝ) := root j 1

@[simp] theorem root_right (c : ℝ) : root 1 c = c := ite_eq_left rfl
@[simp] theorem root_left (c : ℝ) : root (-1) c = a := ite_eq_right (by norm_num)

theorem root_dist (j c : ℝ) : |root j c-atRoot j| ≤ |c-1| := by
  unfold root atRoot
  split <;> simp_all [root]

theorem atRoot_mem (j : ℝ) : atRoot j ∈ Icc a 1 := by
  unfold atRoot root a
  split <;> norm_num

theorem abs_signed {j : ℝ} (hj : sense j) (z : ℝ) : |signed j z| = Real.exp z := by
  rcases hj with rfl|rfl <;> simp [signed]

namespace Law
variable (L : Law)

def rate (j : ℝ) := if j = 1 then L.τ*(1-a)*(1-L.b) else L.τ*(L.b-a)*(1-a)/a

def basePart (p : Param × ℝ) (s : ℝ) := -1/(p.2+s)
def remainder (p : Param × ℝ) (s : ℝ) :=
  (p.2*L.P p.1 1 s p.2-(p.2+s)*L.D p.1 1 s p.2)/(L.U p.1 1 s p.2*(p.2+s))

theorem ramp_eq (j : ℝ) (q : Param) (s z : ℝ) (hp : 0 < L.U q 1 s (signed j z))
    (hs : 0 < signed j z+s) :
    (L.ramp j).rhs q z s =
    q.2.1*L.remainder (q,signed j z) s+signed j z*basePart (q,signed j z) s := by
  change -L.cross q 1 s (signed j z) / L.U q 1 s (signed j z) = _
  dsimp [remainder,basePart,cross]
  field_simp
  unfold U
  ring

theorem root_zero (j c e : ℝ) :
    L.remainder ((c,e,0),0) (root j c) = 0 := by
  unfold root
  split <;> simp [remainder,roots]

theorem rem_center (s : ℝ) :
    L.remainder (center,0) s = -L.τ*(s-a)*(s-L.b)*(s-1)/s := by
  by_cases he : s = 0
  · simp [he,remainder]
  dsimp [remainder,center]
  rw [roots]
  simp only [U,zero_mul,add_zero,zero_add,one_mul,mul_one]
  field_simp
  ring

variable {L} {j : ℝ}
theorem rate_pos (hτ : 0 < L.τ) (hb : L.b ∈ Ioo a 1) (j : ℝ) : 0 < L.rate j := by
  have ha : 0 < a := by norm_num [a]
  have ha' : 0 < 1-a := by norm_num [a]
  have hh := sub_pos.mpr hb.1
  have hh' := sub_pos.mpr hb.2
  unfold rate
  split <;> positivity

theorem rate_d (L : Law) (j : ℝ) :
    HasDerivAt (L.remainder (center,0)) (-L.rate j) (atRoot j) := by
  rw [show L.remainder (center,0) = fun s => -L.τ*(s-a)*(s-L.b)*(s-1)/s from funext L.rem_center]
  let v := atRoot j
  have hv : v ≠ 0 := (lt_of_lt_of_le (by norm_num [a] : 0 < a) (atRoot_mem j).1).ne'
  have hx := hasDerivAt_id' v
  convert! ((((hx.sub_const a).const_mul (-L.τ)).mul (hx.sub_const L.b)).mul
    (hx.sub_const 1)).fun_div hx hv using 1
  dsimp [v,atRoot,root,rate]
  split <;> norm_num [a]; ring

theorem ray_eq (L : Law) (hj : sense j) : L.ray j = atRoot j + j*L.h := by
  rcases hj with rfl|rfl <;> norm_num [ray,atRoot,a] <;> ring

end Law

end DH5.Three
end
