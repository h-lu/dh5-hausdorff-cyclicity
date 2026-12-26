module

public import Solution.LowUniform

/-! ### Integrating the lower contraction with its arctangent primitive -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def time (ε t : ℝ) := Real.arctan (t/ε)/ε

def drop (ε t u : ℝ) := Real.exp (-(1/2)*(time ε u-time ε t))

variable {ε t v γ : ℝ}

theorem time_d (he : 0 < ε) (t : ℝ) : HasDerivAt (time ε) (1/(t^2+ε^2)) t := by
  convert! (((hasDerivAt_id' t).div_const ε).arctan.div_const ε) using 1
  field_simp
  ring

theorem time_inc (he : 0 < ε) (ht : t ≤ v) : time ε t ≤ time ε v :=
  Line.Core.inc ht (fun s _ => ⟨_,time_d he s,by positivity⟩)

theorem time_span (he : 0 < ε) (t : ℝ) : time ε t - time ε (-t) ≤ Real.pi/ε := by
  rw [time,time,neg_div,Real.arctan_neg,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [Real.arctan_lt_pi_div_two (t/ε)]) he.le

theorem drop_le (he : 0 < ε) (ht : t ≤ v) : drop ε t v ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (sub_nonneg.mpr (time_inc he ht)))

theorem drop_d (he : 0 < ε) (t v : ℝ) :
    HasDerivAt (drop ε t) ((-(1/2)/(v^2+ε^2))*drop ε t v) v := by
  convert! (((time_d he v).sub_const (time ε t)).const_mul (-(1/2:ℝ))).exp using 1
  dsimp [drop]; ring

theorem drop_limit (ht : 0 < t) :
    Tendsto (fun ε => drop ε (-t) t) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : 0 < Real.arctan 1 := Real.arctan_pos.mpr one_pos
  apply abs_bound_zero (small_exp hh eventually_mem_nhdsWithin hp)
  filter_upwards [eventually_mem_nhdsWithin,hh.eventually_lt_const ht] with ε he hu
  change 0 < ε at he
  rw [drop,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,time,time,neg_div,Real.arctan_neg]
  have ha := Real.arctan_strictMono ((one_lt_div he).mpr hu)
  field_simp
  linarith only [ha]

namespace Law
variable {L : Law} {κ δ M w y c d : ℝ} {q : Param}

structure LowPath (L : Law) (δ : ℝ) (q : Param) (a b x : ℝ) (u : ℝ → ℝ) : Prop where
  order : a ≤ b
  path : L.bottom.Path b (q,a,x) u
  range : ∀ t ∈ Icc a b, |u t-1| ≤ δ

structure LowZone (L : Law) (κ δ M ε : ℝ) (q : Param) : Prop extends L.LowBound κ δ M where
  close : Close δ q
  pos : 0 < ε
  sq : q.2.1 = ε^2
  fit : 2*M*ε^2 ≤ δ/4

namespace LowZone
variable (h : L.LowZone κ δ M ε q)
include h

theorem test_at (ht : |t| ≤ δ) (hw : |w-1| ≤ δ) :
    0 < L.lowDen q t (ε^2/(t^2+ε^2)) w ∧
    (∃ α ∈ Icc (-κ) (-(1/2)), HasDerivAt (L.lowRate q t (ε^2/(t^2+ε^2))) α w) ∧
    |L.lowError q t (ε^2/(t^2+ε^2)) w| ≤ M ∧
    |L.lowRate q t (ε^2/(t^2+ε^2)) w-L.lowRate (q.1,q.2.1,0) t (ε^2/(t^2+ε^2)) w| ≤ M*|q.2.2| := by
  have he := h.pos
  exact h.test _ _ _ _ _ _ h.close ht hw ⟨by positivity,div_le_one_of_le₀
    (by linarith only [sq_nonneg t]) (by positivity)⟩

theorem pos_den (ht : |t| ≤ δ) (hw : |w-1| ≤ δ) :
    0 < L.lowDen q t (q.2.1/(t^2+q.2.1)) w := by rw [h.sq]; exact (h.test_at ht hw).1

theorem valid (ht : |t| ≤ δ) (hw : |w-1| ≤ δ) : (q,t,w) ∈ L.bottom.domain := by
  have he := h.pos
  have hh : 0 < t^2+q.2.1 := by rw [h.sq]; positivity
  exact ⟨by linarith only [(abs_le.mp hw).1,h.tiny],by
    change 0 < L.cross q t (-1) w
    rw [L.cross_eq _ _ _ hh]
    exact mul_pos hh (h.pos_den ht hw)⟩

end LowZone
end Law

end DH5.Three
end
