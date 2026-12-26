module

public import Solution.LineScale

/-! ### Uniform coefficient estimates on the scaled strip -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {q : Data} {u r w η : ℝ}

theorem dm_range (r : ℝ) : 0 ≤ dm r ∧ dm r ≤ 1 ∧ dm r ≤ v r := by
  have hh := mul_le_of_le_one_right (vp r).le (ml r)
  unfold dm
  have ht := mul_le_of_le_one_left (sub_nonneg.mpr (ml r)) (ml r)
  exact ⟨mul_nonneg (mp r).le (sub_nonneg.mpr (ml r)),
    ht.trans (sub_le_self _ (mp r).le),ht.trans ((small_m r).le.trans hh)⟩

theorem ddm_abs (r : ℝ) : |ddm r| ≤ dm r := by
  rw [ddm,abs_mul,abs_of_nonneg (dm_range r).1]
  apply mul_le_of_le_one_right (dm_range r).1
  rw [abs_le]; constructor <;> linarith only [mp r,ml r]

namespace Small
variable (e : Small q u)
include e

theorem Q (r : ℝ) : |Lane.Q q r| ≤ 7 ∧ |Q₁ q r| ≤ 5*dm r ∧ |Q₂ q r| ≤ 5*dm r := by
  have hh : |q.B-q.f| ≤ 5 := (abs_sub _ _).trans (by linarith only [e.B,e.f])
  refine ⟨?_,?_,?_⟩
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (mp r)]
    linarith only [e.f,mul_le_of_le_one_right (abs_nonneg (q.B-q.f)) (ml r),hh]
  · rw [Q₁,abs_mul,abs_of_nonneg (dm_range r).1]
    exact mul_le_mul_of_nonneg_right hh (dm_range r).1
  rw [Q₂,abs_mul]
  exact mul_le_mul hh (ddm_abs r) (abs_nonneg _) (by norm_num)

theorem R (r : ℝ) : |Lane.R q r| ≤ 2 ∧ |R₁ q r| ≤ 4*dm r ∧ |R₂ q r| ≤ 8*dm r := by
  have hh := dm_range r
  have hv := mul_le_of_le_one_left hh.1 (ml r)
  have hm := mul_le_mul (ml r) (ddm_abs r) (abs_nonneg _) zero_le_one
  refine ⟨?_,?_,?_⟩
  · rw [Lane.R,abs_mul,abs_of_nonneg (sq_nonneg (m r))]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((sq_le (mp r).le (ml r)).trans (ml r))).trans e.C
  · rw [R₁,abs_mul,abs_mul,abs_mul,abs_of_pos (mp r),abs_of_nonneg hh.1,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (ml r)).trans e.C) hh.1]
  rw [R₂,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ht := abs_add_le (dm r^2) (m r*ddm r)
  rw [abs_of_nonneg (sq_nonneg (dm r)),abs_mul,abs_of_pos (mp r)] at ht
  linarith only [mul_le_mul e.C (show |dm r^2+m r*ddm r| ≤ 2*dm r by
    linarith only [ht,sq_le hh.1 hh.2.1,hm]) (abs_nonneg _) (by norm_num)]

theorem pieces (r : ℝ) :
    |q.d*v r| ≤ u*v r ∧ |q.j*v r^2| ≤ (u*v r)^2 ∧
    |q.h| *v r^2*(1+v r) ≤ u*(u*v r)^2+(u*v r)^3 := by
  have ht := vp r
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_nonneg (sq_nonneg (v r)),mul_pow]
  exact ⟨mul_le_mul_of_nonneg_right e.d ht.le,
    mul_le_mul_of_nonneg_right e.j (sq_nonneg _),by
      linarith only [mul_le_mul_of_nonneg_right e.h (show 0 ≤ v r^2*(1+v r) by positivity)]⟩

theorem inhom (hr : u*v r ≤ η) (he : η ≤ 1/2) :
    |H q r| ≤ η^2 ∧ |H₁ q r| ≤ 3*η^2 := by
  have ht := vp r
  have hh := (e.pieces r).2.2
  have hu := mul_pos e.pos ht
  have hs := pow_le_pow_left₀ hu.le hr 2
  have hv := mul_le_mul (hr.trans he) hs (sq_nonneg _) (by norm_num)
  have hw := mul_le_mul e.small hs (sq_nonneg _) (by norm_num)
  rw [H,H₁,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 1+v r),
    abs_mul (-q.h*v r^2),abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (v r)),
    abs_of_pos (by positivity : 0 < 2+3*v r)]
  constructor <;> linarith only [hh,hv,hw,mul_nonneg (abs_nonneg q.h) (sq_nonneg (v r))]

theorem drift (hr : u*v r ≤ η) (he : η ≤ 1) :
    |P q r| ≤ |q.p|+2*η ∧ |P₁ q r| ≤ 3*η ∧ |P₂ q r| ≤ 5*η := by
  obtain ⟨hx,hy,_⟩ := e.pieces r
  have hh := hx.trans hr
  have hv := hy.trans ((sq_le (mul_pos e.pos (vp r)).le (hr.trans he)).trans hr)
  rw [P,P₁,P₂,abs_le,abs_le,abs_le]
  constructor
  · constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hv).1,
      (abs_le.mp hv).2,le_abs_self q.p,neg_le_abs q.p]
  constructor <;> constructor <;>
    linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hv).1,(abs_le.mp hv).2]

end Small

end DH5.Line.Lane
end
