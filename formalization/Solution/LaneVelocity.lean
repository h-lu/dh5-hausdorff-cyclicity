module

public import Solution.LaneTransfer

/-! ### Endpoint velocity and sensitivity to the slope of the starting section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

theorem close_log {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |Real.log x-Real.log y| ≤ d) (hd : d ≤ 1/2) :
    |x-y| ≤ 2*d*y := by
  have ha := Real.add_one_le_exp (Real.log x-Real.log y)
  have hb := Real.add_one_le_exp (Real.log y-Real.log x)
  rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy,le_div_iff₀ hy] at ha
  rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy,le_div_iff₀ hx] at hb
  have hp := (abs_nonneg _).trans h
  have hx' : x ≤ 2*y := by
    linarith only [hb,mul_le_mul_of_nonneg_right ((abs_le.mp h).2.trans hd) hx.le]
  rw [abs_le]
  constructor
  · linarith only [ha,mul_le_mul_of_nonneg_right (abs_le.mp h).1 hy.le,mul_nonneg hp hy.le]
  linarith only [hb,mul_le_mul_of_nonneg_right (abs_le.mp h).2 hx.le,
    mul_le_mul_of_nonneg_left hx' hp]

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem tail_le : Ew (-0.01) T ≤ ω*offset q (r 0) :=
  e.tail.trans (mul_le_mul_of_nonneg_left e.lower e.toNarrow.pos.le)

theorem log_velocity :
    |Real.log (velocity q T r w a)-Real.log (P q (y 0))-q.B*b 0| ≤
      36000*ω*span q (r 0)+0.44*|b 0| := by
  have hp := e.toNarrow.pos
  have ht := e.ap (right_mem_Icc.mpr e.duration.le)
  have ha := e.integral
  rw [residue,residue,e.x₀,Ew_zero,Real.log_one] at ha
  have hh : |q.B*b 0*Ew (-1) T| ≤ Ew (-0.01) T := by
    rw [abs_mul,abs_mul,abs_of_pos (Ew_pos _ _)]
    have hv := mul_le_mul e.basic.B e.bt (abs_nonneg _) (by norm_num)
    apply (mul_le_of_le_one_left (Ew_pos _ _).le (hv.trans (by norm_num [tiny]))).trans
    exact Real.exp_le_exp.mpr (by linarith only [e.duration])
  have h₁ : ω*offset q (r 0) ≤ ω*span q (r 0) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (θp _).le) hp.le
  rw [velocity,Real.log_div e.last.ne' ht.ne',abs_le]
  constructor <;> linarith only [h₁,e.tail_le,(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp e.accuracy).1,(abs_le.mp e.accuracy).2,(abs_le.mp hh).1,(abs_le.mp hh).2,
    mul_pos hp e.sp]

theorem log_bound :
    |Real.log (velocity q T r w a)-Real.log (P q (y 0))| ≤
      36000*ω*span q (r 0)+4*|b 0| := by
  have hh := mul_le_mul_of_nonneg_right e.basic.B (abs_nonneg (b 0))
  rw [← abs_mul] at hh
  linarith only [abs_sub_abs_le_abs_sub
    (Real.log (velocity q T r w a)-Real.log (P q (y 0))) (q.B*b 0),
    e.log_velocity,hh,abs_nonneg (b 0)]

theorem log_coarse :
    |Real.log (velocity q T r w a)-Real.log (P q (y 0))| ≤ 100000*ω := by
  have hp := e.toNarrow.pos
  linarith only [e.log_bound,mul_le_mul_of_nonneg_left e.limit hp.le,e.bs,hp]

theorem rel : |velocity q T r w a - P q (y 0)| ≤ 200000*ω*P q (y 0) := by
  have hs := e.toNarrow.small
  unfold cap at hs
  exact (close_log e.dpos (e.pp (left_mem_Icc.mpr e.duration.le)) e.log_coarse
    (by linarith only [hs])).trans_eq (by ring)

theorem start_diff : |P q (y 0)-P q (r 0)| ≤ 2880*ω*offset q (r 0) :=
  (e.pdiff (left_mem_Icc.mpr e.duration.le)).1.at_zero

theorem absolute : |P q (y 0)| ≤ |q.p|+2*offset q (r 0) := by
  have h := abs_add_le (q.p+q.d*v (r 0)) (q.j*v (r 0)^2)
  have h₁ : |P q (r 0)| ≤ |q.p|+offset q (r 0) := by
    unfold P offset
    linarith only [h,abs_add_le q.p (q.d*v (r 0))]
  have hs := e.toNarrow.small
  unfold cap at hs
  linarith only [abs_sub_abs_le_abs_sub (P q (y 0)) (P q (r 0)),e.start_diff,
    mul_le_mul_of_nonneg_right hs ((sq_nonneg _).trans e.lower),h₁,(sq_nonneg _).trans e.lower]

theorem upper : velocity q T r w a ≤ 2*|q.p|+4*offset q (r 0) := by
  have hs := e.toNarrow.small
  unfold cap at hs
  have hp := e.pp (left_mem_Icc.mpr e.duration.le)
  linarith only [(abs_le.mp e.rel).2,mul_le_mul_of_nonneg_right hs hp.le,hp,
    (le_abs_self _).trans e.absolute]

end Transfer

end DH5.Line.Lane
end
