module

public import Solution.BottomRoute

/-! ### Derivatives of the lower transition in slope coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Bottom

variable {p : Params} {x : ℝ}

theorem jet (hp : Gate p) (hx : -x/64 ∈ inputs) :
    _root_.deriv (cross p) x = -_root_.deriv (T p) (-x/64) ∧
    bend (cross p) x = -bend (T p) (-x/64)/64 := by
  have hu := uniform hp hx
  have hc : C2 (T p) (-x/64) := hu.1.of_le (by norm_num)
  have hg (t : ℝ) : HasDerivAt (fun r : ℝ => -r/64) (-1/64) t :=
    (hasDerivAt_id' t).neg.div_const _
  have he : _root_.deriv (cross p) =ᶠ[𝓝 x] fun r => -_root_.deriv (T p) (-r/64) := by
    filter_upwards [(hg x).continuousAt.eventually (hc.eventually (by simp))] with r hr
    convert! ((C2.d hr).comp r (hg r)).const_mul (64:ℝ) |>.deriv using 1
    ring
  refine ⟨he.eq_of_nhds,?_⟩
  have h₂ : _root_.deriv (fun r => -_root_.deriv (T p) (-r/64)) x =
      -(dd (T p) (-x/64)*(-1/64)) := (hc.dd.comp_of_eq x (hg x) rfl).fun_neg.deriv
  rw [bend,dd,he.deriv_eq,h₂,he.eq_of_nhds,bend]; ring

theorem cross_bound (hp : Gate p) (hx : -x/64 ∈ inputs) :
    0 < -_root_.deriv (cross p) x ∧ -_root_.deriv (cross p) x ≤ factor p ∧
    |bend (cross p) x| ≤ (96*(2/a^2)*size p)/64 := by
  obtain ⟨_,hd,hb,hh⟩ := uniform hp hx
  rw [two_eq] at hh
  rw [(jet hp hx).1,(jet hp hx).2,neg_neg,abs_div,abs_neg,bend,abs_of_nonneg hh.1,
    abs_of_pos (by norm_num : (0:ℝ) < 64)]
  exact ⟨hd,hb,by gcongr; exact hh.2⟩

def bridge (p : Params) (z : ℝ) := cross p (-Real.exp z)

theorem bridge_route (hp : Gate p) (hx : - -Real.exp x/64 ∈ inputs) :
    Route (normalField p) (LogSlope.point 64) (Chart.point (-64)) x (bridge p) := by
  have hr := cross_route hp hx
  have hc : C2 (fun z => -Real.exp z) x := (Real.contDiff_exp.contDiffAt).neg
  exact hr.reparam hc rfl (hr.1.comp x hc) (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun _ => rfl)

theorem bridge_d (hp : Gate p) (hx : - -Real.exp x/64 ∈ inputs) :
    _root_.deriv (bridge p) x = -_root_.deriv (cross p) (-Real.exp x)*Real.exp x := by
  exact (((cross_route hp hx).1.d.comp x (Real.hasDerivAt_exp x).neg).deriv).trans (by ring)

theorem left_bound {C : Orbit} (h : marked (normalField p) 0 C) (he : W C (-a) ∈ inputs) :
    Chart.V C 64 ≤ 64 := by
  rw [← enter h] at he
  norm_num [inputs,Chart.left,a] at he
  linarith only [he.2]

end DH5.Bottom
end
