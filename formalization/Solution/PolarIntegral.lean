module

public import Solution.AngularDiv

/-! ### Full turns and cancellation of exact differentials -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Polar
open intervalIntegral

variable {X : QuadField} {C : Orbit} {T ε : ℝ} {γ : ℝ → Point}

theorem vel_cont (X : QuadField) (hc : Continuous γ) :
    Continuous (fun t => X.eval (γ t)) := by unfold QuadField.eval; fun_prop

theorem angular_lower (hm : IsMinimalPeriodParam X C γ T)
    (h : ∀ t, 0 < det2 (γ t) (X.eval (γ t)))
    (h₀ : (γ 0).1 = 0) (hz : ∃ z ∈ C, z.2 = 0) :
    1 ≤ ∫ t in (0:ℝ)..T, ang 1 (γ t) (X.eval (γ t)) := by
  obtain ⟨hT,hd,ht,rfl,_⟩ := hm
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := hz
  have hper : Function.Periodic γ T := ht
  obtain ⟨r,hr,he⟩ := hper.exists_mem_Ioc hT s 0
  rw [zero_add] at hr
  rw [he] at hs
  have hne (t) : γ t ≠ 0 := fun e => by simpa [e,det2] using h t
  have hc := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hf := vel_cont X hc
  have ha := cont_ang hc hf one_pos hne
  have hp := cont_phaseRate hc hf hne
  have hx : phase (γ r) = 1 := by
    have hx : (γ r).1 ≠ 0 := fun e => hne r (Prod.ext e hs)
    simp [phase,R,hs,hx]
  have hy : phase (γ 0) = 0 := by simp [phase,h₀]
  have hder := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := r)
    (f := fun t => phase (γ t)) (f' := fun t => phaseRate (γ t) (X.eval (γ t)))
    (fun t _ => deriv_phase (hd t) (hne t)) (hp.intervalIntegrable _ _)
  rw [hx,hy,sub_zero] at hder
  conv => lhs; rw [← hder]
  exact (integral_mono_on hr.1.le (hp.intervalIntegrable 0 r) (ha.intervalIntegrable 0 r)
    (fun t _ => phaseRate_le (h t))).trans (integral_mono_interval le_rfl hr.1.le hr.2
      (Eventually.of_forall fun t => (ang_pos one_pos (h t)).le) (ha.intervalIntegrable 0 T))

theorem radial_zero (hm : IsMinimalPeriodParam X C γ T)
    (hne : ∀ t, γ t ≠ 0) {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..T, radial a (γ t) (X.eval (γ t))) = 0 := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hm.2.1 t).continuousAt
  have hr := cont_radial hc (vel_cont X hc) ha hne
  have hT : γ T = γ 0 := by simpa using hm.2.2.1 0
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => deriv_log (hm.2.1 t) ha (hne t))
    (hr.intervalIntegrable _ _),hT,sub_self]

theorem angle_change (hm : IsMinimalPeriodParam X C γ T)
    (hne : ∀ t, γ t ≠ 0) (he : 0 < ε) :
    (∫ t in (0:ℝ)..T, ang 1 (γ t) (X.eval (γ t))) =
      ε * ∫ t in (0:ℝ)..T, ang (ε^2) (γ t) (X.eval (γ t)) := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hm.2.1 t).continuousAt
  have hf := vel_cont X hc
  have h₁ := cont_ang hc hf one_pos hne
  have h₂ : Continuous (fun t => ε*ang (ε^2) (γ t) (X.eval (γ t))) := (continuous_const (y := ε)).mul (cont_ang hc hf (sq_pos_of_pos he) hne)
  have hT : γ T = γ 0 := by simpa using hm.2.2.1 0
  apply sub_eq_zero.mp
  rw [← integral_const_mul,← integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => deriv_change (hm.2.1 t) he (hne t))
    ((h₁.sub h₂).intervalIntegrable _ _),hT,sub_self]

end DH5.Polar
end
