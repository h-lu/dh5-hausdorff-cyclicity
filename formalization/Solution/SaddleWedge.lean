module

public import Solution.SaddleWindow

/-! ### Control of distance from the transition by the horizontal speed -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

def width (K : ℝ) := K*Real.exp K*Real.exp K

namespace Window
variable {s : Data} {z j m : ℝ → ℝ} {x y r K t : ℝ} (e : Window s z x y r K)
include e

theorem Kpos : 0 < K := by linarith only [e.large]
theorem unit : 0 < 1/K := one_div_pos.mpr e.Kpos

theorem size_le (ht : t ∈ Icc x y) :
    |k s z t| ≤ K ∧ |ramp s z t| ≤ K ∧ |vp s z t| ≤ K ∧ |d s z t| ≤ K ∧ |v s z t| ≤ K := by
  have h := e.size t ht
  unfold boundSum at h
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h,abs_nonneg (k s z t),
    abs_nonneg (ramp s z t),abs_nonneg (vp s z t),abs_nonneg (d s z t),abs_nonneg (v s z t)]

theorem velocity (ht : t ∈ Icc x y) : v s z t ≤ K :=
  (le_abs_self _).trans (e.size_le ht).2.2.2.2

theorem lip {a b : ℝ} (ha : x ≤ a) (hab : a ≤ b) (hb : b ≤ y) :
    |v s z b-v s z a| ≤ (b-a)*K :=
  oscillation hab fun t ht =>
    have h : t ∈ Icc x y := ⟨ha.trans ht.1,ht.2.trans hb⟩
    ⟨_,e.v_d h,(e.size_le h).2.2.1⟩

theorem div_mono {a b : ℝ} (ha : x ≤ a) (hab : a ≤ b) (hb : b ≤ y) :
    d s z a ≤ d s z b ∧ d s z b-d s z a ≤ (b-a)*2 := by
  have h (t) (ht : t ∈ Icc a b) : t ∈ Icc x y := ⟨ha.trans ht.1,ht.2.trans hb⟩
  exact ⟨inc hab fun t ht => ⟨_,e.d_d (h t ht),(e.div _ (h t ht)).1⟩,
    upper hab fun t ht => ⟨_,e.d_d (h t ht),(e.div _ (h t ht)).2⟩⟩

theorem positive_d {σ : ℝ} (hσ : σ^2 = 1) (ht : t ∈ Icc x y)
    (hh : 1/K ≤ side s z t σ) :
    1/(K*Real.exp K) ≤ side s z t σ*Real.exp (σ*ramp s z t) := by
  have hr := abs_le.mp (e.size_le ht).2.1
  have hs : -K ≤ σ*ramp s z t := by
    rcases sq_eq_one_iff.mp hσ with h|h <;> rw [h] <;> linarith only [hr.1,hr.2]
  rw [one_div,mul_inv,← Real.exp_neg,← one_div]
  exact mul_le_mul hh (Real.exp_le_exp.mpr hs) (Real.exp_pos _).le (e.unit.le.trans hh)

theorem wedge (ht : t ∈ Icc x y) : |t-r| ≤ width K * v s z t := by
  have hp := e.Kpos
  have hz := e.speed _ ht
  have he := e.speed _ e.center
  have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (abs_le.mp (e.size_le ht).2.1).2) hz.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le.mp (abs_le.mp (e.size_le ht).2.1).1)) hz.le
  unfold width
  by_cases hr : r ≤ t
  · have hh := climb (f := fun u => 1*v s z u*Real.exp (1*ramp s z u))
      (K := 1/(K*Real.exp K)) hr (fun u hu => by
        have hx : u ∈ Icc x y := ⟨e.center.1.trans hu.1,hu.2.trans ht.2⟩
        exact ⟨_,e.side_d hx (by norm_num),e.positive_d (by norm_num) hx
          (e.after u ⟨hu.1,hu.2.trans ht.2⟩)⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    rw [one_mul,one_mul,one_mul,one_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
    have h₃ := mul_nonneg (show 0 ≤ v s z r from he.le) (Real.exp_pos (ramp s z r)).le
    change v s z t*_ ≤ _ at h₁
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ (mul_pos hp (Real.exp_pos K)).le,
      mul_nonneg h₃ (mul_pos hp (Real.exp_pos K)).le]
  have hh := climb (f := fun u => -1*v s z u*Real.exp (-1*ramp s z u))
    (K := 1/(K*Real.exp K)) (le_of_not_ge hr) (fun u hu => by
      have hx : u ∈ Icc x y := ⟨ht.1.trans hu.1,hu.2.trans e.center.2⟩
      exact ⟨_,e.side_d hx (by norm_num),e.positive_d (by norm_num) hx
        (e.before u ⟨ht.1.trans hu.1,hu.2⟩)⟩)
  rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hr))]
  simp only [neg_one_mul] at hh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  have h₃ := mul_nonneg (show 0 ≤ v s z r from he.le) (Real.exp_pos (-ramp s z r)).le
  change v s z t*_ ≤ _ at h₂
  linarith only [hh,mul_le_mul_of_nonneg_right h₂ (mul_pos hp (Real.exp_pos K)).le,
    mul_nonneg h₃ (mul_pos hp (Real.exp_pos K)).le]

theorem div_close (ht : t ∈ Icc x y) :
    |d s z t-d s z r| ≤ 2*width K * v s z t := by
  have hh := abs_le.mp (e.wedge ht)
  rw [abs_le]
  rcases le_total r t with h|h
  · have h₁ := e.div_mono e.center.1 h ht.2
    constructor <;> linarith only [h₁.1,h₁.2,hh.1,hh.2]
  have h₁ := e.div_mono ht.1 h e.center.2
  constructor <;> linarith only [h₁.1,h₁.2,hh.1,hh.2]

end Window

end DH5.Line.Core
end
