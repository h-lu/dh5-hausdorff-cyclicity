module

public import Solution.LaneTrace

/-! ### Cancellation in the logarithmic second derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def adjusted (q : Data) (r n : ℝ → ℝ) (D t : ℝ) :=
  D*n t+(law q).trace (r t) 0

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem adj_step (D : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (adjusted q r n D)
      (-Tr q (r t) (w t)*align q r w a D t+
        (Tr q (r t) (w t)-Tr q (r t) 0)*V q (r t) (w t)+Tw q (r t) (w t)*D*b t) t := by
  convert! ((e.dn ht).const_mul D).add (trace_d q (e.dr ht) (hasDerivAt_const t (0:ℝ))) using 1
  unfold align; ring

theorem adj_d (hv : velocity q T r w a ≤ ω) (ht : t ∈ Icc 0 T) :
    ∃ d, HasDerivAt (adjusted q r n (velocity q T r w a)) d t ∧
      Env t d (4000000*ω*span q (r 0)) (-0.2) := by
  refine ⟨_,e.adj_step _ ht,?_⟩
  have hs := e.strip t ht
  have hp := e.toNarrow.pos
  have h₁ : Env t (Tr q (r t) (w t)) (120*span q (r 0)) 0.002 := by
    apply hs.tr_est.trans
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (e.span_bound ht).le (by norm_num)
  have h₂ : Env t (Tr q (r t) (w t)-Tr q (r t) 0) (300*ω*span q (r 0)) (-0.79) := by
    have hh := ((e.dm ht).mul (e.toNarrow.height ht)).scale (by norm_num : (0:ℝ) ≤ 100)
    apply hs.trace_err.2.trans
    rw [mul_assoc (100:ℝ)]
    exact (hh.weaken ht.1 (by
      change 100*(θ (r 0)*(3*ω)) ≤ 300*ω*(θ (r 0)+offset q (r 0))
      linarith only [mul_nonneg hp.le (off_nn q (r 0))])
      (by norm_num : (0.001:ℝ)+ -0.8 ≤ -0.79)).le
  have h₃ : Env t (b t) (7*span q (r 0)) (-0.49) := by
    have hh := (e.slope e.bt e.toNarrow ht).mul (e.growth e.bt ht).1
    rw [ratio,div_mul_cancel₀ _ (e.ap ht).ne'] at hh
    apply hh.weaken ht.1 _ (by norm_num)
    have he : θ (r 0) ≤ span q (r 0) := le_add_of_nonneg_right (off_nn _ _)
    have hw : ω ≤ 1/72 := e.toNarrow.small.trans (by norm_num [cap])
    linarith only [e.tilt,he,mul_le_mul_of_nonneg_right hw e.sp.le]
  have ha := (h₁.neg.mul (e.compensated ht)).rate ht.1
    (by norm_num : (0.002:ℝ)+ -0.25 ≤ -0.2)
  have hb := (h₂.mulc (hs.radial.1.trans (by norm_num [tiny] : 21*tiny ≤ 1))).rate ht.1
    (by norm_num : (-0.79:ℝ) ≤ -0.2)
  have hc := (h₃.cmul (show |Tw q (r t) (w t)*velocity q T r w a| ≤ 70*ω by
    rw [abs_mul,abs_of_pos e.dpos]
    exact mul_le_mul hs.Tr_est.2 hv e.dpos.le (by norm_num))).rate ht.1
      (by norm_num : (-0.49:ℝ) ≤ -0.2)
  exact ((ha.add hb).add hc).raise (by linarith only [mul_pos hp e.sp])

theorem adj_integral (hv : velocity q T r w a ≤ ω) :
    |adjusted q r n (velocity q T r w a) T-adjusted q r n (velocity q T r w a) 0| ≤
      20000000*ω*span q (r 0) := by
  have hp := e.toNarrow.pos
  have hh := e.sp
  have h := (area (left_mem_Icc.mpr e.duration.le) (show (0:ℝ)<0.2 by norm_num)
    (by positivity) (fun _ ht => e.adj_d hv ht)).at_zero
  exact h.trans_eq (by ring)

theorem terminal :
    |velocity q T r w a*bend f (r 0)-adjusted q r n (velocity q T r w a) T| ≤
      200*ω*span q (r 0) := by
  let D := velocity q T r w a
  let X := r T
  let Y := w T
  have hi := right_mem_Icc.mpr e.duration.le
  have hs := e.strip _ hi
  have hp := e.toNarrow.pos
  have he : D*bend f (r 0)-adjusted q r n D T =
      (law q).trace X Y-(law q).trace X 0-D*Vw q X Y*deriv f (r 0)/V q X Y := by
    have ha := e.ap hi
    have hv := e.last
    unfold adjusted D X Y velocity
    rw [e.second_eq]
    field_simp
    ring
  have hh : |deriv f (r 0)| ≤ V q X Y*Ew (-0.01) T := by
    rw [abs_of_neg e.neg]
    apply e.end_slope.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right e.excess (Ew_pos (-0.01) T).le)
    rw [← Ew_add]; exact Real.exp_le_exp.mpr (by linarith only [e.duration])
  have hu : |D*Vw q X Y*deriv f (r 0)/V q X Y| ≤ 11*Ew (-0.01) T := by
    rw [abs_div,abs_of_pos e.last,div_le_iff₀ e.last,abs_mul,abs_mul,abs_of_pos e.dpos]
    have hz : D*|Vw q X Y| ≤ 11 :=
      (mul_le_mul e.dle hs.width.1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (mul_le_mul hz hh (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hw : w T ≤ 3*Ew (-0.01) T := by
    have hw := e.toNarrow.small.trans (by norm_num [cap] : cap ≤ 1)
    exact ((e.toNarrow.height hi).weaken e.duration.le
      (by linarith only [hw] : 3*ω ≤ 3) (by norm_num : (-0.8:ℝ) ≤ -0.01)).le
  rw [he]
  apply (abs_sub _ _).trans
  have hi' : Ew (-0.01) T ≤ ω*span q (r 0) :=
    e.tail_le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (θp _).le) hp.le)
  have hd : |(law q).trace X Y-(law q).trace X 0| ≤ 50*w T := hs.trace_err.1
  linarith only [hu,hw,hd,hi',mul_pos hp e.sp]

end Transfer

end DH5.Line.Lane
end
