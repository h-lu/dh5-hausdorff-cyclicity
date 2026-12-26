module

public import Solution.Rate

/-! ### Normalized errors at the middle section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope

variable {p : ℕ → Params} {C : ℕ → Orbit} {t g : ℕ → ℝ}

theorem Center.limits (h : Sequence p C 0) (hg : Tendsto g atTop (𝓝 0))
    (hc : ∀ᶠ i in atTop, Center (p i) (C i) (t i) (g i)) :
    Tendsto (fun i => jump (p i) (C i) (t i)) atTop (𝓝 0) ∧
    Tendsto (fun i => step (middleMap (p i) (t i)) (value (C i) (-1))) atTop (𝓝 1) ∧
    Tendsto (fun i => (step (middleMap (p i) (t i)) (value (C i) (-1))-1)/g i) atTop (𝓝 0) ∧
    Tendsto (fun i => bend (middleMap (p i) (t i)) (value (C i) (-1))/g i) atTop (𝓝 0) := by
  have ht := (hg.pow 2).const_mul (8:ℝ)
  norm_num at ht
  have ha := hc.mono fun i hi => hi.bound (h.orbit i)
  have hh : ∀ᶠ i in atTop, 0 < step (middleMap (p i) (t i)) (value (C i) (-1)) ∧
      |Real.log (step (middleMap (p i) (t i)) (value (C i) (-1)))| ≤ 8*g i^2 := by
    filter_upwards [hc,ha] with i hi hj
    rw [step,Real.log_inv,abs_neg]
    exact ⟨inv_pos.mpr (act (h.orbit i) ((by norm_num : (-1:ℝ)<0).trans hi.pos)).pos,hj.2.1⟩
  refine ⟨abs_bound_zero ht (ha.mono fun _ hi => hi.1),?_,exp_ratio hg hh,
    ratio_small (K := 8*Real.exp 1) hg ?_⟩
  · have hl := abs_bound_zero (g := fun i =>
        Real.log (step (middleMap (p i) (t i)) (value (C i) (-1)))) ht (hh.mono fun _ hi => hi.2)
    have hr := hl.rexp
    rw [Real.exp_zero] at hr
    exact hr.congr' (hh.mono fun _ hi => Real.exp_log hi.1)
  filter_upwards [ha,ht.eventually_lt_const one_pos] with i hi hj
  rw [mul_right_comm]
  exact hi.2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hj.le) (by positivity))

def through (p : Params) (C : Orbit) (b t : ℝ) (d : Track.Shot) :=
  middleMap p t ∘ Upper.flight C b d

variable {p : Params} {C : Orbit} {b t : ℝ} {d : Track.Shot}

theorem through_route (h : marked (normalField p) 0 C) (hd : Upper.Passage p C b d)
    (ht : 0 < t) :
    Route (normalField p) (Upper.start (Upper.W C b)) (LogSlope.point t) b (through p C b t d) ∧
    through p C b t d b = value C t := by
  have ha := act h ((by norm_num : (-1:ℝ)<0).trans ht)
  have he : Upper.flight C b d b = value C (-1) := hd.endpoint
  have hh : Route (normalField p) (LogSlope.point (-1)) (LogSlope.point t)
      (Upper.flight C b d b) (middleMap p t) := he.symm ▸ ha.route
  exact ⟨hh.comp hd.route,by rw [through,comp_apply,he]; exact ha.endpoint⟩

theorem through_jet (h : marked (normalField p) 0 C) (hd : Upper.Passage p C b d)
    (ht : 0 < t) (hn : step (Upper.flight C b d) b ≠ 0) :
    step (through p C b t d) b = step (Upper.flight C b d) b*step (middleMap p t) (value C (-1)) ∧
    changeRate (through p C b t d) b = (changeRate (Upper.flight C b d) b-
      bend (middleMap p t) (value C (-1)))*step (middleMap p t) (value C (-1)) := by
  have ha := act h ((by norm_num : (-1:ℝ)<0).trans ht)
  have he : Upper.flight C b d b = value C (-1) := hd.endpoint
  have hc : C2 (middleMap p t) (Upper.flight C b d b) := he.symm ▸ ha.route.1
  have hm : deriv (middleMap p t) (Upper.flight C b d b) ≠ 0 := he.symm ▸ ha.pos.ne'
  have hf : C2 (Upper.flight C b d) b := hd.route.1
  rw [through,step_comp hc hf,rate_comp hc hf hm (step_ne hn),he]
  exact ⟨rfl,rfl⟩

end DH5.Infinity
end
