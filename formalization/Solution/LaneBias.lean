module

public import Solution.LaneVelocity

/-! ### Quantitative drift correction at flat and slanted launches -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def bias (q : Data) (ω x : ℝ) := θ x*|q.p|+ω*offset q x

variable {q : Data} {x ω : ℝ}
theorem off_nn (q : Data) (x : ℝ) : 0 ≤ offset q x := by unfold offset; positivity
theorem bias_le (q : Data) (ω x : ℝ) : ω*offset q x ≤ bias q ω x :=
  le_add_of_nonneg_left (mul_nonneg (θp _).le (abs_nonneg _))
theorem bias_ge (q : Data) (x : ℝ) (hp : 0 < ω) :
    θ x*|q.p| ≤ bias q ω x := le_add_of_nonneg_right (mul_nonneg hp.le (off_nn _ _))

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem budget (hp : |q.p| ≤ ω) (ho : offset q (r 0) ≤ ω) :
    (ω*span q (r 0)+|b 0|)*P q (y 0) ≤ 10*bias q ω (r 0) := by
  have h := e.toNarrow.pos
  have hs : ω ≤ 1 := e.toNarrow.small.trans (by norm_num [cap])
  have hv : |q.p|+2*offset q (r 0) ≤ 3*ω := by linarith only [hp,ho]
  have ht : ω*span q (r 0) ≤ θ (r 0)+offset q (r 0) :=
    mul_le_of_le_one_left e.sp.le hs
  have hθ := θl (r 0)
  have h₁ := mul_le_mul ht ((le_abs_self _).trans e.absolute)
    (e.pp (left_mem_Icc.mpr e.duration.le)).le (by have := θp (r 0); have := off_nn q (r 0); positivity)
  have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans e.absolute) (abs_nonneg (b 0))
  have he := off_nn q (r 0)
  have h₃ := mul_le_mul_of_nonneg_left (e.limit) h.le
  have h₄ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans e.absolute) (mul_pos h e.sp).le
  unfold bias
  linarith only [h₂,h₄,mul_le_mul_of_nonneg_right e.tilt (abs_nonneg q.p),
    mul_le_mul_of_nonneg_right e.bs he,mul_le_mul_of_nonneg_right h₃ he,
    mul_le_mul_of_nonneg_right ht (abs_nonneg q.p),mul_le_mul_of_nonneg_right hp he,
    mul_nonneg (θp (r 0)).le (abs_nonneg q.p),mul_nonneg h.le he]

theorem absolute_error (hp : |q.p| ≤ ω) (ho : offset q (r 0) ≤ ω) :
    |velocity q T r w a-P q (r 0)| ≤ 1000000*bias q ω (r 0) := by
  have hv := e.pp (left_mem_Icc.mpr e.duration.le)
  have hw := e.toNarrow.pos
  have hs := e.toNarrow.small
  unfold cap at hs
  have h₁ := close_log e.dpos hv e.log_bound (by
    linarith only [hs,e.bs,mul_le_mul_of_nonneg_left e.limit hw.le])
  have h₂ := abs_sub_le (velocity q T r w a) (P q (y 0)) (P q (r 0))
  linarith only [h₁,h₂,e.start_diff,e.budget hp ho,bias_le q ω (r 0),
    mul_nonneg hw.le (off_nn q (r 0)),mul_nonneg (abs_nonneg (b 0)) hv.le]

theorem right_log (hc : 1.9 ≤ q.B) (hb : b 0 ≤ -0.9*θ (r 0)) :
    Real.log (velocity q T r w a)-Real.log (P q (y 0)) ≤ -θ (r 0)+36000*ω*offset q (r 0) := by
  have hh : b 0 ≤ 0 := by linarith only [hb,θp (r 0)]
  have he := (abs_le.mp e.log_velocity).2
  rw [abs_of_nonpos hh] at he
  change _ ≤ 36000*ω*(θ (r 0)+offset q (r 0))+_ at he
  have hs := e.toNarrow.small
  unfold cap at hs
  linarith only [he,hb,mul_le_mul_of_nonpos_right hc hh,θp (r 0),
    mul_le_mul_of_nonneg_right hs (θp (r 0)).le]

theorem right_error (hp : |q.p| ≤ ω) (ho : offset q (r 0) ≤ ω) (hx : θ (r 0) ≤ ω)
    (hc : 1.9 ≤ q.B) (hb : b 0 ≤ -0.9*θ (r 0)) :
    velocity q T r w a-P q (r 0) ≤ -0.25*θ (r 0)*|q.p|+1000000*ω*offset q (r 0) := by
  let D := velocity q T r w a
  let R := P q (y 0)
  let X := θ (r 0)
  let Y := offset q (r 0)
  have hd : 0 < D := e.dpos
  have hr : 0 < R := e.pp (left_mem_Icc.mpr e.duration.le)
  have hw := e.toNarrow.pos
  have hs : ω ≤ 0.000001 := e.toNarrow.small.trans (by norm_num [cap])
  have hl : R ≤ 2*D := by
    change _ ≤ 2*velocity q T r w a
    have he := e.rel
    change |velocity q T r w a-R| ≤ 200000*ω*R at he
    linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_right hs hr.le,hr]
  have hp' : |q.p| ≤ R+2*Y := by
    have h₁ : |P q (r 0)-q.p| ≤ Y := by
      rw [P,show q.p+q.d*v (r 0)+q.j*v (r 0)^2-q.p = q.d*v (r 0)+q.j*v (r 0)^2 by ring]
      exact abs_add_le _ _
    have hh : |R-P q (r 0)| ≤ 2880*ω*Y := e.start_diff
    have hy : 0 ≤ Y := off_nn _ _
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp hh).1,(abs_le.mp hh).2,hr,hy,mul_le_mul_of_nonneg_right hs hy]
  have hd' : D ≤ 1 := by
    show velocity q T r w a ≤ 1
    linarith only [e.upper,hp,ho,hs]
  have hz := Real.add_one_le_exp (Real.log R-Real.log D)
  rw [Real.exp_sub,Real.exp_log hr,Real.exp_log hd,le_div_iff₀ hd] at hz
  have h₁ : Real.log D-Real.log R ≤ -X+36000*ω*Y := e.right_log hc hb
  have h₂ : R-P q (r 0) ≤ 2880*ω*Y := (abs_le.mp e.start_diff).2
  have h₃ : X ≤ ω := hx
  have h₄ : 0 ≤ X := (θp _).le
  have hy : 0 ≤ Y := off_nn _ _
  change D-P q (r 0) ≤ -0.25*X*|q.p|+1000000*ω*Y
  linarith only [hz,mul_le_mul_of_nonneg_right h₁ hd.le,h₂,mul_le_mul_of_nonneg_right h₃ hy,
    mul_le_mul_of_nonneg_left hp' h₄,mul_le_mul_of_nonneg_left hl h₄,
    mul_le_mul_of_nonneg_left hd' (mul_nonneg hw.le hy),mul_nonneg hw.le hy,mul_nonneg h₄ hd.le]

end Transfer

end DH5.Line.Lane
end
