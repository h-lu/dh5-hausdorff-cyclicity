module

public import Solution.LaneRates

/-! ### The rapidly decaying direction of the initial variation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

theorem forced_bound {T A : ℝ} {f u : ℝ → ℝ} (hA : 0 < A)
    (h₀ : |f 0| ≤ A) (h : ∀ t ∈ Icc 0 T, ∃ d,
      HasDerivAt f (d+u t*f t) t ∧ u t ≤ -0.9 ∧ Env t d (A/4) (-0.5)) :
    ∀ t ∈ Icc 0 T, Env t (f t) A (-0.5) := by
  have hh (s : ℝ) (hs : |s| ≤ 1) : ∀ t ∈ Icc 0 T, s*f t ≤ A*Ew (-0.5) t := by
    have hd (t) (ht : t ∈ Icc 0 T) := (h t ht).choose_spec
    have hc := Outward.guard (z := fun t => A*Ew (-0.5) t-s*f t)
      (d := fun t => A*(-0.5*Ew (-0.5) t)-s*(deriv f t)) (a := 0) (b := T) (L := 0)
      (fun t ht => ((Ew_d _ _).const_mul A).sub
        ((hd t ht).1.differentiableAt.hasDerivAt.const_mul s))
    have h₁ : 0 ≤ A*Ew (-0.5) 0-s*f 0 := by
      rw [Ew_zero,mul_one,sub_nonneg]
      apply (le_abs_self _).trans
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans h₀
    intro t ht
    apply sub_nonneg.mp (hc h₁ _ t ht)
    intro r hr he
    obtain ⟨d,hd,hg,hv⟩ := h r hr
    have he' : s*f r = A*Ew (-0.5) r := (sub_eq_zero.mp he).symm
    have h₂ : s*d ≤ A/4*Ew (-0.5) r :=
      ((hv.cmul hs).raise (one_mul (A/4)).le).le
    rw [hd.deriv,mul_add s,mul_left_comm s (u r),he']
    linarith only [mul_le_mul_of_nonneg_right hg (mul_pos hA (Ew_pos (-0.5) r)).le,h₂,
      mul_pos hA (Ew_pos (-0.5) r)]
  intro t ht
  rw [Env,abs_le]
  constructor <;> linarith only [hh 1 (by norm_num) t ht,hh (-1) (by norm_num) t ht]

def damping (q : Data) (r w a b : ℝ → ℝ) (t : ℝ) :=
  Ww q (r t) (w t)+Vr q (r t) (w t)+Vw q (r t) (w t)*ratio a b t

namespace Jacobi
variable {q : Data} {u T t : ℝ} {r w j a b n f : ℝ → ℝ}
variable {ω : ℝ} (e : Jacobi q u T r w j a b n f) (hb : |b 0| ≤ tiny)
include e hb

theorem damp (ht : t ∈ Icc 0 T) :
    |damping q r w a b t+1| ≤ 0.002 ∧ damping q r w a b t ≤ -0.9 := by
  have h := e.strip _ ht
  have h₀ : |damping q r w a b t+1| ≤ 0.002 := by
    rw [damping,show Ww q (r t) (w t)+Vr q (r t) (w t)+Vw q (r t) (w t)*ratio a b t+1 =
      Ww q (r t) (w t)+1+Vr q (r t) (w t)+Vw q (r t) (w t)*ratio a b t by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul]
    exact (add_le_add (add_le_add h.jac.1 h.radial.2.1)
      (mul_le_mul h.width.1 (e.slim hb ht) (abs_nonneg _) (by norm_num))).trans
        (by norm_num [tiny])
  exact ⟨h₀,by linarith only [(abs_le.mp h₀).2]⟩

variable (m : Narrow q u T r w ω)
include m

theorem correction (ht : t ∈ Icc 0 T) :
    Env t (ratio a b t-b 0*Ew (-1) t)
      (72*ω*span q (r 0)+0.008*|b 0|) (-0.5) := by
  have ha := m.sp
  have hp := m.pos
  let A := 72*ω*span q (r 0)+0.008*|b 0|
  have hA : 0 < A := by unfold A; positivity
  apply forced_bound (f := fun t => ratio a b t-b 0*Ew (-1) t)
    (u := damping q r w a b) hA _ _ t ht
  · simp only [ratio,e.x₀,div_one,Ew_zero,mul_one,sub_self,abs_zero]; exact hA.le
  intro s hs
  let d := Wr q (r s) (w s)+(damping q r w a b s+1)*(b 0*Ew (-1) s)
  obtain ⟨h₀,h₁⟩ := e.damp hb hs
  refine ⟨d,?_,h₁,?_⟩
  · convert! (e.riccati hb hs).sub ((Ew_d (-1) s).const_mul (b 0)) using 1
    unfold d damping; ring
  have h₂ : Env s (b 0*Ew (-1) s) |b 0| (-1) := by
    rw [Env,abs_mul,abs_of_pos (Ew_pos _ _)]
  apply (((m.wr hs).rate hs.1 (by norm_num : (-0.79:ℝ) ≤ -0.5)).add
    ((h₂.cmul h₀).rate hs.1 (by norm_num : (-1:ℝ) ≤ -0.5))).raise
  unfold A; exact le_of_eq (by ring)

theorem slope (ht : t ∈ Icc 0 T) :
    Env t (ratio a b t) (72*ω*span q (r 0)+2*|b 0|) (-0.5) := by
  have h : Env t (b 0*Ew (-1) t) |b 0| (-1) := by rw [Env,abs_mul,abs_of_pos (Ew_pos _ _)]
  have hh := (e.correction hb m ht).add (h.rate ht.1 (by norm_num : (-1:ℝ) ≤ -0.5))
  rw [sub_add_cancel] at hh
  exact hh.raise (by linarith only [abs_nonneg (b 0)])

end Jacobi

end DH5.Line.Lane
end
