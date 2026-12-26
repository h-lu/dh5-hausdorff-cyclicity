module

public import Solution.LaneLogBend

/-! ### Estimates at the starting section and the normalized second jet -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem initial_turn (hj : C2 j (r 0)) : |n 0| *ω ≤ 1000*span q (r 0) := by
  have hs := e.zero
  have h := hs
  rw [e.initial] at h
  have hh := e.mouth.cross h
  let U := span q (r 0)
  have hp := e.toNarrow.pos
  have hθ : θ (r 0) ≤ U := le_add_of_nonneg_right (off_nn _ _)
  have hx : 0 < U := e.sp
  have hf : |Vr q (r 0) (w 0)+Vw q (r 0) (w 0)*b 0| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add hs.radial.2.1
      (mul_le_mul hs.width.1 e.bt (abs_nonneg _) (by norm_num))).trans (by norm_num [tiny])
  have hw : |Wr q (r 0) (w 0)| ≤ 18*U := by
    have h₁ := (e.wr (left_mem_Icc.mpr e.duration.le)).at_zero
    exact h₁.trans (mul_le_mul_of_nonneg_right (by
      linarith only [e.toNarrow.small.trans (by norm_num [cap] : cap ≤ 1)] :
      18*ω ≤ 18) hx.le)
  have hv : |Ww q (r 0) (w 0)| ≤ 2 := by
    have ht := hs.jac.1
    unfold tiny at ht
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2]
  have hi : |deriv (Lane.initial q j) (r 0)| ≤ 100*U := by
    rw [input_d q hj,← e.initial,← e.y₀]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans
    rw [abs_mul,abs_neg,abs_mul (V _ _ _),abs_mul (Ww _ _ _)]
    linarith only [mul_le_mul hf e.tilt (abs_nonneg _) zero_le_one,hw,
      mul_le_mul (hs.radial.1.trans (by norm_num [tiny] : 21*tiny ≤ 1))
        e.curve0 (abs_nonneg _) zero_le_one,mul_le_mul hv e.tilt (abs_nonneg _) (by norm_num),
      hθ,hx]
  rw [e.v₀,abs_div,abs_of_pos e.transverse,div_mul_eq_mul_div,div_le_iff₀ e.transverse]
  change |deriv (Lane.initial q j) (r 0)| *ω ≤ 1000*U*Lane.initial q j (r 0)
  linarith only [mul_le_mul_of_nonneg_right hi hp.le,
    mul_le_mul_of_nonneg_left hh.1 hx.le,mul_pos hp hx]

theorem base_trace (hp : |q.p| ≤ ω) :
    |(law q).trace (r 0) 0+1-q.p| ≤ 4*offset q (r 0)+ω*span q (r 0) := by
  let x := r 0
  have he : (law q).trace (r 0) 0+1-q.p = -P₁ q x+l x*(P q x-q.p)+(1-m x)*q.p := by
    change -Vr q x 0+Ww q x 0+1-q.p = _
    unfold Ww V Vr l; ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_neg,abs_mul,abs_of_pos (zero_lt_one.trans_le (lp x))]
    change _ ≤ 4*offset q x
    linarith only [P₁_bound q x,mul_le_mul (ll x) (P_diff q x) (abs_nonneg _) (by norm_num)]
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (ml _)),mul_comm]
  exact mul_le_mul hp ((trange x).trans (le_add_of_nonneg_right (off_nn _ _)))
    (sub_nonneg.mpr (ml _)) e.toNarrow.pos.le

theorem bend_error (hj : C2 j (r 0)) (hp : |q.p| ≤ ω)
    (hv : velocity q T r w a ≤ ω^2) :
    |velocity q T r w a*bend f (r 0)+1-q.p| ≤
      30000000*ω*span q (r 0)+4*offset q (r 0) := by
  have hw := e.toNarrow.pos
  have hω : ω ≤ 1 := e.toNarrow.small.trans (by norm_num [cap])
  have h₁ := e.adj_integral (hv.trans (sq_le hw.le hω))
  have h₂ : |velocity q T r w a*n 0| ≤ 1000*ω*span q (r 0) := by
    rw [abs_mul,abs_of_pos e.dpos]
    linarith only [mul_le_mul_of_nonneg_right hv (abs_nonneg (n 0)),
      mul_le_mul_of_nonneg_right (e.initial_turn hj) hw.le]
  rw [adjusted,adjusted] at h₁
  have h₃ := e.terminal
  rw [adjusted] at h₃
  have h₄ := e.base_trace hp
  rw [abs_le]
  constructor <;> linarith only [mul_pos hw e.sp,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₄).1,
    (abs_le.mp h₄).2]

theorem launch_bound :
    |launchRatio r w b| ≤ 4 ∧ |launchRatio r w b-1| *ω ≤ 7*θ (r 0) := by
  have hl := e.mouth.lower
  rw [← e.initial] at hl
  have hp := e.toNarrow.pos
  have hw := e.zero.pos
  have hh : |b 0/w 0| ≤ 2 := by
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    linarith only [hl,e.bs]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_of_pos (zero_lt_one.trans_le (lp _))]
    linarith only [ll (r 0),hh]
  rw [launchRatio,add_sub_right_comm]
  have h₁ : |l (r 0)-1| ≤ θ (r 0) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (lp _)),l]
    linarith only [trange (r 0)]
  have h₂ : |b 0/w 0| *ω ≤ 6*θ (r 0) := by
    rw [abs_div,abs_of_pos hw,div_mul_eq_mul_div,div_le_iff₀ hw]
    linarith only [mul_le_mul_of_nonneg_right e.tilt hp.le,
      mul_le_mul_of_nonneg_left hl (θp (r 0)).le]
  linarith only [mul_le_mul_of_nonneg_right (abs_add_le (l (r 0)-1) (b 0/w 0)) hp.le,
    mul_le_mul h₁ (e.toNarrow.small.trans (by norm_num [cap] : cap ≤ 1)) hp.le
      (θp (r 0)).le,h₂]

end Transfer

end DH5.Line.Lane
end
