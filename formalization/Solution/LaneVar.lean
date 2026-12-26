module

public import Solution.LaneBudget

/-! ### Logarithmic derivative of the side transfer -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

structure Jacobi (q : Data) (u T : ℝ) (r w j a b n f : ℝ → ℝ) : Prop
    extends Flight q u T r w, Plane.Result (law q) T j r w a b n f where
  initial : w 0 = j (r 0)
  transverse : 0 < Plane.initial (law q) j (r 0)
  last : 0 < V q (r T) (w T)

def det (q : Data) (r w a b : ℝ → ℝ) (t : ℝ) :=
  -V q (r t) (w t)*b t - W q (r t) (w t)*a t

variable {q : Data} {u T t : ℝ} {r w j a b n f : ℝ → ℝ}
namespace Jacobi
variable (e : Jacobi q u T r w j a b n f)
include e

theorem da (ht : t ∈ Icc 0 T) :
    HasDerivAt a (-Vr q (r t) (w t)*a t-Vw q (r t) (w t)*b t) t := by
  rw [sub_eq_add_neg,← neg_mul]; exact e.x _ ht

theorem db (ht : t ∈ Icc 0 T) :
    HasDerivAt b (Wr q (r t) (w t)*a t+Ww q (r t) (w t)*b t) t := e.y _ ht

theorem dn (ht : t ∈ Icc 0 T) :
    HasDerivAt n (Tr q (r t) (w t)*a t+Tw q (r t) (w t)*b t) t := e.curve _ ht

theorem pos (ht : t ∈ Icc 0 T) : 0 < det q r w a b t := by
  exact (mul_pos (Real.exp_pos _) e.transverse).trans_eq (e.variation _ ht).symm

theorem first_eq : (-deriv f (r 0))*V q (r T) (w T) = det q r w a b T := by
  rw [neg_mul,← mul_neg]; exact e.first

theorem neg : deriv f (r 0) < 0 :=
  neg_pos.mp (pos_of_mul_pos_left (e.first_eq.trans_gt (e.pos (right_mem_Icc.mpr e.duration.le)))
    e.last.le)

theorem start : det q r w a b 0 = Plane.initial (law q) j (r 0) := by
  rw [det,e.x₀,e.y₀,e.initial,mul_one]; rfl

theorem det_d (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => Real.log (det q r w a b t)) ((law q).trace (r t) (w t)) t := by
  have hd : HasDerivAt (det q r w a b)
      ((law q).trace (r t) (w t)*det q r w a b t) t := by
    convert! (((V_d q (e.dr ht) (e.dw ht)).neg.mul (e.db ht)).sub
      ((W_d q (e.dr ht) (e.dw ht)).mul (e.da ht))) using 1
    change (-Vr q (r t) (w t)+Ww q (r t) (w t))*det q r w a b t = _
    simp only [det,Pi.neg_apply]; ring
  simpa only [mul_div_cancel_right₀ _ (e.pos ht).ne'] using hd.log (e.pos ht).ne'

theorem logarithm {U : ℝ → ℝ} (hh : Budget q T r w U) :
    |Real.log (-deriv f (r 0))+T+Real.log (V q (r T) (w T))-
      Real.log (Plane.initial (law q) j (r 0))| ≤ 52*(U T-U 0) := by
  have he (t) (ht : t ∈ Icc 0 T) :
      |(law q).trace (r t) (w t)+1| ≤ 52*err q (r t) (w t) := by
    have h := (e.strip _ ht).transport
    have h' := abs_add_le (-Vr q (r t) (w t)) (Ww q (r t) (w t)+1)
    rw [abs_neg,← add_assoc] at h'
    exact h'.trans (by linarith only [h.2.1,h.2.2.1])
  have h (s : ℝ) (hs : |s| ≤ 1) :
      s*(Real.log (det q r w a b T)+T)-s*Real.log (det q r w a b 0) ≤ 52*(U T-U 0) := by
    have hu : s*(Real.log (det q r w a b T)+T)-52*U T ≤
        s*(Real.log (det q r w a b 0)+0)-52*U 0 := by
      apply Core.dec (f := fun t => s*(Real.log (det q r w a b t)+t)-52*U t) e.duration.le
      intro t ht
      obtain ⟨d,hd,hv⟩ := hh t ht
      refine ⟨_,(((e.det_d ht).add (hasDerivAt_id' t)).const_mul s).sub (hd.const_mul 52),?_⟩
      apply sub_nonpos.mpr
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) hs).trans
      exact (he _ ht).trans (mul_le_mul_of_nonneg_left hv (by norm_num))
    linarith only [hu]
  have h₁ := h 1 (by norm_num)
  have h₂ := h (-1) (by norm_num)
  rw [e.start,← e.first_eq,Real.log_mul (neg_ne_zero.mpr e.neg.ne) e.last.ne'] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Jacobi

end DH5.Line.Lane
end
