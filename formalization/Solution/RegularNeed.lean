module

public import Solution.RegularDust

/-! ### A common necessary inequality from nonnegative forcing or wrong neutral curvature -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

def Need (p D E L b z : ℝ) : Prop :=
  (D-L*E)*(1-p) ≤ 1000000000*(D+E)*z+b*D*E

variable {p D E L b z A F : ℝ}

theorem need (hd : 0 < D) (he : 0 < E) (hl : 0 < L) (hu : L ≤ 2) (hz : 0 ≤ z)
    (ha : |A-(1-p)| ≤ 100000000*z) (hf : |F-(1-p)| ≤ 100000000*z)
    (h : D*F ≤ E*L*A+8*E*z+b*D*E) : Need p D E L b z := by
  unfold Need
  linarith only [h,mul_le_mul_of_nonneg_left (abs_le.mp hf).1 hd.le,
    mul_le_mul_of_nonneg_left (abs_le.mp ha).2 (mul_pos he hl).le,
    mul_le_mul_of_nonneg_right hu (mul_nonneg he.le hz),mul_nonneg hd.le hz,
    mul_nonneg he.le hz]

theorem log_compare (hd : 0 < D) (he : 0 < E) (hl : 0 < L) (hu : L ≤ 2)
    (hz : z ∈ Icc (0:ℝ) (1/2)) (ha : 0 < A) (hf : 0 < F) (hA : A ≤ 2)
    (h : Real.log D+Real.log F ≤ Real.log E+Real.log L+Real.log A+z) :
    D*F ≤ E*L*A+8*E*z := by
  rw [← Real.log_mul hd.ne' hf.ne',← Real.log_mul he.ne' hl.ne',
    ← Real.log_mul (mul_pos he hl).ne' ha.ne'] at h
  have h₁ := Real.exp_le_exp.mpr h
  rw [Real.exp_log (mul_pos hd hf),Real.exp_add,Real.exp_log (mul_pos (mul_pos he hl) ha)] at h₁
  have h₂ : Real.exp z ≤ 1+2*z := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-z))
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z))
      (show 0 ≤ 1+2*z by linarith only [hz.1]),
      mul_le_mul_of_nonneg_right hz.2 hz.1]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_pos (mul_pos he hl) ha).le,
    mul_le_mul_of_nonneg_left (mul_le_mul hu hA ha.le (by norm_num)) (mul_nonneg he.le hz.1)]

theorem bend_compare {f g R W : ℝ}
    (hd : 0 < D) (he : 0 < E) (hl : 0 < L) (hu : L ≤ 2) (hz : 0 ≤ z)
    (h : R*(f*L)+g*L+W ≤ b)
    (hr : |R| * |f| ≤ z) (hd' : D ≤ 1) :
    D*(-E*b) ≤ E*L*(-D*g)+8*E*z+|W| *D*E := by
  have h₁ : -(R*f) ≤ z := (neg_le_abs _).trans (by rw [abs_mul]; exact hr)
  linarith only [mul_le_mul_of_nonneg_left h (mul_pos hd he).le,
    mul_le_mul_of_nonneg_left h₁ (mul_pos (mul_pos hd he) hl).le,
    mul_le_mul_of_nonneg_right (mul_le_mul hd' hu hl.le zero_le_one) (mul_nonneg he.le hz),
    mul_le_mul_of_nonneg_left (neg_le_abs W) (mul_pos hd he).le,mul_nonneg he.le hz]

theorem budget_bounds {q : Data} {μ K ω x D : ℝ} {d : Shot} {g y : ℝ → ℝ}
    (e : Estimate q μ K ω d g x y D) :
    |amplitude μ d g x D-(1-q.p)| ≤ 100000000*budget q ω x ∧
    |curvature g x D-(1-q.p)| ≤ 100000000*budget q ω x := by
  rw [budget,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000000)]
  exact ⟨le_min e.amp.1 e.amp.2,le_min e.curv.1 e.curv.2⟩

theorem budget_order {p : Params} {c x y ω : ℝ} (h : x ≤ y) (hw : 0 ≤ ω) :
    budget (coeff p c (-1)) ω y ≤ budget (coeff p c 1) ω x := by
  have hv : v y ≤ v x := Real.exp_le_exp.mpr (neg_le_neg h)
  apply min_le_min le_rfl
  apply add_le_add (mul_le_mul_of_nonneg_right (min_le_min le_rfl hv) hw)
  unfold offset
  simp only [coeff,abs_mul,abs_of_pos (vp _),abs_pow,abs_neg,abs_one,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vp y).le hv 2) (abs_nonneg _))

end DH5.Line.Regular
end
