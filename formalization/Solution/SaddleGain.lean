module

public import Solution.SaddleWedge

/-! ### A lower bound for the divergence in the narrow part of an expanding passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

def depth (s : Data) (z : ℝ → ℝ) (r : ℝ) := -Real.log (v s z r)
def cost (x y K : ℝ) := (y-x)*(2*width K)+2*K
def factor (K : ℝ) := K*(4*K+2)

namespace Window
variable {s : Data} {z j m : ℝ → ℝ} {x y r K t : ℝ} (e : Window s z x y r K)
include e

theorem logs (ht : t ∈ Icc x y) (hv : 1/K ≤ v s z t) : |Real.log (v s z t)| ≤ K := by
  have he : 0 < v s z t := e.speed _ ht
  have h₁ := Real.log_le_sub_one_of_pos he
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [Real.log_inv] at h₂
  have hh := (div_le_iff₀ e.Kpos).mp hv
  have h₃ : (v s z t)⁻¹ ≤ K := by rw [← one_div,div_le_iff₀ he,mul_comm]; exact hh
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,e.velocity ht]

variable (h : Jet s z x y j m)
include h

theorem differential {a b σ D : ℝ} (h₀ : 0 ≤ D) (hD : d s z r ≤ D)
    (ha : x ≤ a) (hb : b ≤ y) (hab : a ≤ b)
    (hs : ∀ u ∈ Icc a b, 1/K ≤ side s z u σ) :
    fluxLog s z j b-fluxLog s z j a ≤ (b-a)*(2*width K) +
      D*K*((σ*Real.log (v s z b)+ramp s z b)-(σ*Real.log (v s z a)+ramp s z a)) := by
  have ht := upper (K := 2*width K)
    (f := fun t => fluxLog s z j t-D*K*(σ*Real.log (v s z t)+ramp s z t)) hab (fun t hu => by
      have hi : t ∈ Icc x y := ⟨ha.trans hu.1,hu.2.trans hb⟩
      have hv : 0 < v s z t := e.speed _ hi
      have hh := (div_le_iff₀ e.Kpos).mp (hs t hu)
      refine ⟨_,(h.flux_d hi).sub ((e.log_d hi σ).const_mul (D*K)),?_⟩
      field_simp
      linarith only [hD,(abs_le.mp (e.div_close hi)).2,mul_le_mul_of_nonneg_left hh h₀])
  linarith only [ht]

theorem estimate {D : ℝ} (h₀ : 0 ≤ D) (hD : d s z r ≤ D) (he : 1 ≤ depth s z r) :
    Real.log (j y) ≤ cost x y K + D*factor K*depth s z r := by
  have h₁ := e.differential h h₀ hD le_rfl e.center.2 e.center.1 e.before
  have h₂ := e.differential h h₀ hD e.center.1 le_rfl e.center.2 e.after
  have ha := left_mem_Icc.mpr e.span.le
  have hb := right_mem_Icc.mpr e.span.le
  have hx := abs_le.mp (e.logs ha e.left)
  have hy := abs_le.mp (e.logs hb e.right)
  have hf : fluxLog s z j x = Real.log (v s z x) := by rw [fluxLog,h.start,mul_one]
  have hg : fluxLog s z j y = Real.log (v s z y)+Real.log (j y) :=
    Real.log_mul (e.speed _ hb).ne' (h.pos _ hb).ne'
  have hh : Real.log (v s z x)+Real.log (v s z y)+ramp s z y-ramp s z x ≤
      4*K*depth s z r := by
    linarith only [hx.2,hy.2,(abs_le.mp (e.size_le ha).2.1).1,(abs_le.mp (e.size_le hb).2.1).2,
      mul_le_mul_of_nonneg_left he e.Kpos.le]
  rw [hf] at h₁
  rw [hg] at h₂
  have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg h₀ e.Kpos.le)
  unfold cost factor depth at *
  linarith only [h₁,h₂,hx.2,hy.1,hm]

theorem gain (he : 1 ≤ depth s z r)
    (hg : cost x y K+factor K < Real.log (j y)) :
    1/depth s z r < d s z r ∧ Real.log (j y) ≤ cost x y K+K*factor K*depth s z r := by
  refine ⟨?_,e.estimate h e.Kpos.le ((le_abs_self _).trans (e.size_le e.center).2.2.2.1) he⟩
  by_contra! hn
  have hp := zero_lt_one.trans_le he
  have hh := e.estimate h (by positivity) hn he
  apply hg.not_ge
  convert hh using 1
  field_simp

end Window

end DH5.Line.Core
end
