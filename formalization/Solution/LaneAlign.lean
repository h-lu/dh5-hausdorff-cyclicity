module

public import Solution.LaneBias

/-! ### Compensating a change of starting abscissa by the arrival time -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def align (q : Data) (r w a : ℝ → ℝ) (D t : ℝ) := V q (r t) (w t)-D*a t

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem dle : velocity q T r w a ≤ 1 := by
  have hp := e.zero.bound
  have ho := e.off
  unfold tiny at hp ho
  linarith only [e.upper,hp,ho]

theorem b_bound (ht : t ∈ Icc 0 T) :
    Env t (b t) (146*ω) (-0.49) := by
  have hp := e.toNarrow.pos
  have hh := (e.slope e.bt e.toNarrow ht).mul (e.growth e.bt ht).1
  rw [ratio,div_mul_cancel₀ _ (e.ap ht).ne'] at hh
  apply hh.weaken ht.1 _ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left e.limit hp.le,e.bs]

theorem w_bound (ht : t ∈ Icc 0 T) :
    Env t (W q (r t) (w t)) (7*ω) (-0.8) := by
  have h := e.toNarrow.height ht
  have h₁ := h.cmul ((e.strip _ ht).shrink.trans (by norm_num [tiny] : 42*tiny ≤ 1))
  have h₂ := (e.htiny ht).rate ht.1 (by norm_num : (-0.89:ℝ) ≤ -0.8)
  exact ((h.neg.add h₁).add h₂).raise (by
    linarith only [mul_le_mul_of_nonneg_left (e.off.trans (by norm_num [tiny] :
      2*tiny ≤ 1)) e.toNarrow.pos.le])

theorem align_d (ht : t ∈ Icc 0 T) (D : ℝ) :
    HasDerivAt (align q r w a D)
      (-Vr q (r t) (w t)*align q r w a D t+Vw q (r t) (w t)*(W q (r t) (w t)+D*b t)) t := by
  convert! (V_d q (e.dr ht) (e.dw ht)).sub ((e.da ht).const_mul D) using 1
  unfold align; ring

theorem compensated (ht : t ∈ Icc 0 T) :
    Env t (align q r w a (velocity q T r w a) t) (32000*ω) (-0.25) := by
  let D := velocity q T r w a
  let m := align q r w a D
  let h := fun s => -Vr q (r s) (w s)*m s+Vw q (r s) (w s)*(W q (r s) (w s)+D*b s)
  have hp := e.toNarrow.pos
  have hh : |m t| ≤ Track.decay (16*(2000*ω)) t := by
    apply Track.estimate (u := m) (f := h) e.duration.le (by positivity)
      (fun _ hi => e.align_d hi D) _ _ t ht
    · intro s hs
      have h₁ := ((e.w_bound hs).rate hs.1 (by norm_num : (-0.8:ℝ) ≤ -0.49)).add
        ((e.b_bound hs).cmul (show |D| ≤ 1 by rw [abs_of_pos e.dpos]; exact e.dle))
      have h₂ := (h₁.cmul (e.strip _ hs).width.1).weaken hs.1
        (show 11*(7*ω+1*(146*ω)) ≤ 2000*ω by linarith only [hp])
        (by norm_num : (-0.49:ℝ) ≤ -0.25)
      apply (abs_add_le _ _).trans
      apply add_le_add _ (by
        rw [Track.decay,show -s/4 = -0.25*s by ring]; exact h₂)
      rw [abs_mul,abs_neg]
      linarith only [mul_le_mul_of_nonneg_right ((e.strip _ hs).radial.2.1.trans
        (by norm_num [tiny] : 21*tiny ≤ 1/8)) (abs_nonneg (m s))]
    have ha := e.ap (right_mem_Icc.mpr e.duration.le)
    dsimp only [m,align,D,velocity]
    rw [div_mul_cancel₀ _ ha.ne',sub_self,abs_zero]
    exact (Track.decay_pos (by positivity) _).le
  rw [Track.decay,show 16*(2000*ω) = 32000*ω by ring,show -t/4 = -0.25*t by ring] at hh
  exact hh

end Transfer

end DH5.Line.Lane
end
