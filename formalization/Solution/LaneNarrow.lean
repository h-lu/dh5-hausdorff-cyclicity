module

public import Solution.LaneEnvelope

/-! ### A small launch height and exponentially small forcing -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def cap : ℝ := 1/10^30
def offset (q : Data) (x : ℝ) := |q.d*v x|+|q.j*v x^2|
def span (q : Data) (x : ℝ) := min 1 (v x) + offset q x
def size (q : Data) (x : ℝ) := |q.p|+offset q x

structure Narrow (q : Data) (u T : ℝ) (r w : ℝ → ℝ) (ω : ℝ) : Prop
    extends Flight q u T r w where
  pos : 0 < ω
  small : ω ≤ cap
  start : w 0 ≤ 2*ω
  constant : q.j = u^2
  flat : |q.h|/u^3 ≤ Ew (-0.9) T
  tail : Ew (-0.01) T ≤ ω*(u*v (r 0))^2

namespace Narrow
variable {q : Data} {u T t ω : ℝ} {r w : ℝ → ℝ} (e : Narrow q u T r w ω)
include e

theorem zero : Strip q u tiny (r 0) (w 0) := e.strip _ (left_mem_Icc.mpr e.duration.le)
theorem finish : Strip q u tiny (r T) (w T) := e.strip _ (right_mem_Icc.mpr e.duration.le)

theorem off : offset q (r 0) ≤ 2*tiny := by
  have ht := e.basic.pieces (r 0)
  have hu := e.zero.near
  exact add_le_add (ht.1.trans hu)
    (ht.2.1.trans ((sq_le (mul_pos e.basic.pos (vp _)).le
      (hu.trans (by norm_num [tiny]))).trans hu)) |>.trans (by linarith)

theorem lower : (u*v (r 0))^2 ≤ offset q (r 0) := by
  rw [offset,e.constant,mul_pow,abs_of_nonneg
    (mul_nonneg (sq_nonneg u) (sq_nonneg (v (r 0))))]
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem sp : 0 < span q (r 0) := add_pos_of_pos_of_nonneg (lt_min one_pos (vp _))
  ((sq_nonneg _).trans e.lower)

theorem limit : span q (r 0) ≤ 2 := by
  unfold span
  exact (add_le_add (min_le_left _ _) e.off).trans (by norm_num [tiny])

theorem htiny (ht : t ∈ Icc 0 T) :
    Env t (H q (r t)) (ω*offset q (r 0)) (-0.89) := by
  have hv := vp (r t)
  have hu := e.basic.pos
  have hi := (e.strip _ ht).near
  have h₁ : u^3*v (r t)^2*(1+v (r t)) ≤ 1 := by
    have hh := pow_le_pow_left₀ (mul_pos hu hv).le hi 2
    have hg := pow_le_pow_left₀ (mul_pos hu hv).le hi 3
    have he := mul_le_mul e.basic.small hh (sq_nonneg _) (by norm_num)
    unfold tiny at he hg
    linarith only [he,hg]
  have h₂ : |H q (r t)| ≤ |q.h|/u^3 := by
    rw [H,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (v (r t))),
      abs_of_pos (by positivity : 0 < 1+v (r t)),le_div_iff₀ (pow_pos hu 3)]
    linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg q.h)]
  apply (Env.tail (k := -(0.89:ℝ)) _ (by norm_num) ht.2)
  apply (show Env T (H q (r t)) (Ew (-0.01) T) (-0.89) from ?_).raise
    (e.tail.trans (mul_le_mul_of_nonneg_left e.lower e.pos.le))
  rw [Env,← Ew_add,show (-0.01:ℝ)+ -0.89 = -0.9 by norm_num]
  exact h₂.trans e.flat

theorem height (ht : t ∈ Icc 0 T) : Env t (w t) (3*ω) (-0.8) := by
  have hh : w t-3*ω*Ew (-0.8) t ≤ 0 := by
    have h := Core.upper_exp (x := 0) (y := t) (K := -0.9)
      (u := fun s => w s-3*ω*Ew (-0.8) s) ht.1 (by
        intro s hs
        have hi : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
        refine ⟨_,(e.dw hi).sub ((Ew_d (-0.8) s).const_mul (3*ω)),?_⟩
        have hr := e.strip s hi
        have h₀ := (le_abs_self _).trans (hr.shrink.trans (by norm_num [tiny] :
          42*tiny ≤ 1/10))
        have h₁ := (e.htiny hi).weaken hs.1 (mul_le_mul_of_nonneg_left
          (e.off.trans (by norm_num [tiny] : 2*tiny ≤ 1/10)) e.pos.le)
          (by norm_num : (-0.89:ℝ) ≤ -0.8)
        unfold W
        linarith only [mul_le_mul_of_nonneg_right h₀ hr.pos.le,h₁.le,
          mul_pos e.pos (Ew_pos (-0.8) s)])
    rw [Ew_zero] at h
    exact h.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [e.start,e.pos])
      (Real.exp_pos _).le)
  rw [Env,abs_of_pos (e.strip _ ht).pos]
  exact sub_nonpos.mp hh

end Narrow

end DH5.Line.Lane
end
