module

public import Solution.LaneNorm
public import Solution.SaddleLimit

/-! ### Subexponential curvature bounds for long side maps -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {q : Data} {u T t : ℝ} {r w j a b n f : ℝ → ℝ}
variable {J E B : ℝ}

theorem coordinates_small (hJ : 1 ≤ J) (h : norm₂ J a b t ≤ E) :
    |a t| ≤ E+1 ∧ |b t| ≤ E+1 := by
  unfold norm₂ at h
  have hh := mul_le_mul_of_nonneg_right
    (one_le_pow₀ hJ (n := 2)) (sq_nonneg (b t))
  constructor
  · rw [abs_le]; constructor <;> linarith only [h,hh,sq_nonneg (b t),
      sq_nonneg (a t+1/2),sq_nonneg (a t-1/2)]
  rw [abs_le]; constructor <;> linarith only [h,hh,sq_nonneg (a t),
    sq_nonneg (b t+1/2),sq_nonneg (b t-1/2)]

namespace Jacobi
variable (e : Jacobi q u T r w j a b n f)
include e

theorem second_eq :
    bend f (r 0) = n T+((law q).trace (r T) (w T)*a T-
      Vw q (r T) (w T)*deriv f (r 0))/V q (r T) (w T) := by
  have hh := e.second
  change bend f (r 0)+ -Vw q (r T) (w T)*deriv f (r 0)/ -V q (r T) (w T) =
    (law q).trace (r T) (w T)*(-a T/ -V q (r T) (w T))+n T at hh
  rw [neg_mul,neg_div_neg_eq,neg_div_neg_eq,← mul_div_assoc] at hh
  rw [sub_div]; linarith only [hh]

theorem bend_bound (hB : 1 ≤ B) (hn : |n 0| ≤ B)
    (hs : 1 ≤ B*V q (r T) (w T)) (hf : -deriv f (r 0) ≤ 1)
    (he : 1 ≤ E) (hg : ∀ t ∈ Icc 0 T, |a t| ≤ E ∧ |b t| ≤ E) :
    |bend f (r 0)| ≤ (14*B+100*T)*E := by
  have hE := zero_lt_one.trans_le he
  have hh := Core.oscillation (f := n) (K := 100*E) e.duration.le (by
    intro t ht
    refine ⟨_,e.dn ht,?_⟩
    have h := (e.strip _ ht).Tr_est
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul (h.1.trans (by norm_num [tiny] : 200*tiny ≤ 1))
      (hg _ ht).1 (abs_nonneg _) zero_le_one,
      mul_le_mul h.2 (hg _ ht).2 (abs_nonneg _) (by norm_num),hE])
  have hi := right_mem_Icc.mpr e.duration.le
  have ht := e.strip T hi
  have hw : |(law q).trace (r T) (w T)| ≤ 2 := by
    have hd := ht.trace
    unfold tiny at hd
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2]
  have hv := e.last
  have h₁ : |((law q).trace (r T) (w T)*a T-
      Vw q (r T) (w T)*deriv f (r 0))/V q (r T) (w T)| ≤ 13*B*E := by
    rw [abs_div,abs_of_pos hv,div_le_iff₀ hv]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_neg e.neg]
    linarith only [mul_le_mul hw (hg T hi).1 (abs_nonneg _) (by norm_num),
      mul_le_mul ht.width.1 hf (neg_nonneg.mpr e.neg.le) (by norm_num),
      mul_le_mul_of_nonneg_right hs hE.le,he]
  rw [e.second_eq]
  apply (abs_add_le _ _).trans
  linarith only [h₁,le_mul_of_one_le_right (zero_le_one.trans hB) he,
    abs_sub_abs_le_abs_sub (n T) (n 0),hh,hn]

theorem bend_energy {U : ℝ → ℝ} (hJ : 1 ≤ J) (hh : Budget q T r w U)
    (hB : 1 ≤ B) (hn : |n 0| ≤ B) (hb : |b 0| ≤ 1)
    (hs : 1 ≤ B*V q (r T) (w T)) (hf : -deriv f (r 0) ≤ 1)
    (hR : 11/J*T+(20+4*J)*(U T-U 0) ≤ E) (he : 0 ≤ E) :
    |bend f (r 0)| ≤ (14*B+100*T)*((2+J^2)*Real.exp E) := by
  have he' := Real.one_le_exp he
  have hj : 1 ≤ 2+J^2 := by linarith only [sq_nonneg J]
  apply e.bend_bound hB hn hs hf (one_le_mul_of_one_le_of_one_le hj he')
  intro t ht
  rw [← sub_add_cancel ((2+J^2)*Real.exp E) 1]
  apply coordinates_small hJ
  have h₁ : norm₂ J a b 0 ≤ 1+J^2 := by
    rw [norm₂,e.x₀]
    have hh' : b 0^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
    linarith only [mul_le_mul_of_nonneg_left hh' (sq_nonneg J)]
  have h₂ := (e.energy hJ hh ht).trans (mul_le_mul h₁
    (Real.exp_le_exp.mpr hR) (Real.exp_pos _).le (by positivity))
  linarith only [h₂,he']

end Jacobi

end DH5.Line.Lane
end
