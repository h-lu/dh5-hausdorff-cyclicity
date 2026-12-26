module

public import Solution.ScalarFlow

/-! ### Exponential of the first variation and the logarithmic derivative of a transition -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar
open Variation intervalIntegral

variable {a b t x : ℝ} {F G H φ : Eqn}

theorem linear_eq {v g : ℝ → ℝ} (hg : ContinuousOn g (uIcc a b))
    (hv : ∀ t ∈ uIcc a b, HasDerivAt v (g t * v t) t) :
    v b = Real.exp (∫ t in a..b, g t) * v a := by
  let c := clampIcc (min a b) (max a b) min_le_max
  let k := fun t => g (c t)
  have hc : Continuous k :=
    (continuousOn_iff_continuous_domRestrict.mp hg).comp (continuous_clampIcc _ _ _)
  have he (t) (ht : t ∈ uIcc a b) : k t = g t := by
    dsimp only [k,c]; rw [clampIcc_of_mem _ ht]
  let w := fun t => Real.exp (∫ r in a..t, k r)
  have hp (t) : 0 < w t := Real.exp_pos _
  have hd (t) : HasDerivAt w (w t*k t) t := by
    exact (integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).exp
  have hder (t) (ht : t ∈ uIcc a b) : HasDerivAt (fun s => v s/w s) 0 t := by
    convert (hv t ht).fun_div (hd t) (hp t).ne' using 1
    rw [he t ht]; ring
  have h := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f' := fun _ => (0:ℝ)) hder
    intervalIntegrable_const
  rw [integral_zero,eq_comm,sub_eq_zero,show w a = 1 by simp [w],div_one,div_eq_iff (hp b).ne'] at h
  rw [h,mul_comm,show w b = _ from congrArg Real.exp (integral_congr he)]

theorem log_deriv {v u f g : ℝ → ℝ} (hp : ∀ t ∈ uIcc a b, v t ≠ 0)
    (hv : ∀ t ∈ uIcc a b, HasDerivAt v (f t * v t) t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt u (g t*v t*v t+f t*u t) t)
    (hg : ContinuousOn g (uIcc a b)) :
    u b/v b = u a/v a + ∫ t in a..b, g t*v t := by
  have hd (t) (ht : t ∈ uIcc a b) : HasDerivAt (fun r => u r/v r) (g t*v t) t := by
    convert (hu _ ht).fun_div (hv _ ht) (hp _ ht) using 1
    have := hp _ ht
    field_simp; ring
  have hc : ContinuousOn v (uIcc a b) := fun t ht => (hv _ ht).continuousAt.continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hd ((hg.mul hc).intervalIntegrable)]
  abel

namespace Flow
variable (h : Flow F a b x φ) (hp : Partials F G H a b x φ)
  (hg : ContinuousOn (fun t => G t (φ t x)) (uIcc a b))
include h hp hg

theorem d_eq (ht : t ∈ uIcc a b) :
    V φ t x = Real.exp (∫ r in a..t, G r (φ r x)) := by
  have hs := uIcc_subset_uIcc_left ht
  rw [linear_eq (v := fun r => V φ r x) (hg.mono hs) (fun r hr => h.d_ode hp (hs hr)),
    h.d_start,mul_one]

theorem d_pos (ht : t ∈ uIcc a b) : 0 < V φ t x := by
  rw [h.d_eq hp hg ht]; exact Real.exp_pos _

theorem dd_eq (hh : ContinuousOn (fun t => H t (φ t x)) (uIcc a b)) :
    V (V φ) b x/V φ b x =
      ∫ t in a..b, H t (φ t x)*Real.exp (∫ r in a..t, G r (φ r x)) := by
  rw [log_deriv (v := fun t => V φ t x) (u := fun t => V (V φ) t x)
    (f := fun t => G t (φ t x)) (fun _ ht => (h.d_pos hp hg ht).ne')
    (fun _ ht => h.d_ode hp ht) (fun _ ht => h.dd_ode hp ht) hh,h.dd_start,zero_div,zero_add]
  apply integral_congr
  intro t ht
  simp only [h.d_eq hp hg ht]

end Flow
end DH5.Scalar
end
