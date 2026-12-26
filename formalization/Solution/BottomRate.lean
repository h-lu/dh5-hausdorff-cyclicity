module

public import Solution.BottomStrip

/-! ### Sharp exponential rate of the lower variation -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom
open intervalIntegral

def rate (ε t : ℝ) := -(1-t)/(t^2+ε^2)

def primitive (ε t : ℝ) :=
  -Real.arctan (t/ε)/ε+Real.log (t^2+ε^2)/2

variable {ε b : ℝ}

theorem rate_cont (he : 0 < ε) : Continuous (rate ε) := by
  apply Continuous.div _ _ (fun t => (by positivity : 0 < t^2+ε^2).ne') <;> fun_prop

theorem primitive_deriv (he : 0 < ε) (t : ℝ) : HasDerivAt (primitive ε) (rate ε t) t := by
  have ht := hasDerivAt_id' t
  have hp : 0 < t^2+ε^2 := by positivity
  convert! (((ht.div_const ε).arctan.neg).div_const ε).add
    ((((ht.fun_pow 2).add_const (ε^2)).log hp.ne').div_const 2) using 1
  dsimp [rate]
  field_simp
  ring

theorem rate_integral (he : 0 < ε) (b : ℝ) :
    (∫ t in -b..b, rate ε t) = -2*Real.arctan (b/ε)/ε := by
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv he t)
    ((rate_cont he).intervalIntegrable _ _),primitive,primitive,neg_div ε b,Real.arctan_neg,neg_sq]
  ring

theorem rate_bound (he : 0 < ε) (hb : 0 < b) :
    (∫ t in -b..b, rate ε t) ≤ 2/b-Real.pi/ε := by
  rw [rate_integral he]
  have ha := Real.arctan_le_self (inv_pos.mpr (div_pos hb he)).le
  rw [Real.arctan_inv_of_pos (div_pos hb he),inv_div] at ha
  field_simp at ha ⊢
  linarith only [ha]

variable {p : Params} {C : Orbit} {t w : ℝ}

theorem FW_bound (hw : 0 < w) (hs : 0 < speed p t w)
    (ht : t ≤ 1) (hg : 0 ≤ g p t) (hv : 0 ≤ F p t w) :
    FW p t w ≤ rate p.ε t := by
  have hl : speed p t w ≤ t^2+p.ε^2 := sub_le_self _ (div_nonneg hg hw.le)
  apply le_trans (b := -(1-t)/speed p t w)
  · exact div_le_div_of_nonneg_right
      (sub_le_self _ (mul_nonneg hv (div_nonneg hg (sq_nonneg _)))) hs.le
  rw [rate,div_le_div_iff₀ hs (hs.trans_le hl)]
  exact mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr (sub_nonneg.mpr ht))

theorem cont_speed (h : marked (normalField p) 0 C) :
    Continuous (fun t => speed p t (W C t)) := by
  have hc := (envelope h).continuous
  have hn (t) := (pos h.2 t).ne'
  unfold speed g; fun_prop

theorem cont_F (h : marked (normalField p) 0 C) :
    Continuous (fun t => F p t (W C t)) := by
  have hc := (envelope h).continuous
  apply Continuous.div _ (cont_speed h) (fun t => (speed_pos h t).ne')
  unfold f; fun_prop

theorem cont_FW (h : marked (normalField p) 0 C) :
    Continuous (fun t => FW p t (W C t)) := by
  have hc := (envelope h).continuous
  have hf := cont_F h
  have hn (t) := (pos h.2 t).ne'
  apply Continuous.div _ (cont_speed h) (fun t => (speed_pos h t).ne')
  have hn₂ (t) := pow_ne_zero 2 (hn t)
  unfold g; fun_prop

def var (p : Params) (C : Orbit) (t : ℝ) :=
  Real.exp (∫ s in -a..t, FW p s (W C s))

theorem var_pos (p : Params) (C : Orbit) (t : ℝ) : 0 < var p C t := Real.exp_pos _

theorem var_deriv (h : marked (normalField p) 0 C) (t : ℝ) :
    HasDerivAt (var p C) (var p C t*FW p t (W C t)) t := by
  have hc := cont_FW h
  exact (integral_hasDerivAt_right (hc.intervalIntegrable (-a) t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).exp

theorem Strip.g_pos (h : Strip p C) (ht : t ∈ Icc (-a) a) : 0 < g p t :=
  Bottom.g_pos h.field h.delta ((abs_le.mpr ht).trans a_small)

theorem Strip.rate (h : Strip p C) :
    var p C a ≤ Real.exp (2/a)*Real.exp (-Real.pi/p.ε) := by
  rw [var,← Real.exp_add,Real.exp_le_exp,neg_div,← sub_eq_add_neg]
  refine (integral_mono_on (neg_le_self a_pos.le) ((cont_FW h.orbit).intervalIntegrable _ _)
    ((rate_cont h.eps).intervalIntegrable _ _) ?_).trans (rate_bound h.eps a_pos)
  intro t ht
  exact FW_bound (pos h.orbit.2 t) (speed_pos h.orbit t)
    (ht.2.trans (by norm_num [a])) (h.g_pos ht).le (h.bounds t ht).2.1.le

end DH5.Bottom
end
