module

public import Solution.LaunchSigns

/-! ### The unrotated reference shot approximates an explicit translation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law

variable {k B ε c : ℝ} (S : Setup k)

def multiplier := Real.exp S.J.N/S.J.N
def target (c : ℝ) := -(S.multiplier * intercept 0 c)
def error (ε : ℝ) := lowErr S.J S.V ε + S.K 1*ε^2 +
  S.multiplier*(S.trail ε 0+S.slack (S.initialDepth ε))

theorem multiplier_pos : 0 < S.multiplier := div_pos (Real.exp_pos _) S.low.positive

theorem error_zero : Tendsto S.error (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun ε => S.trail ε 0) (𝓝[>] 0) (𝓝 0) := by
    have hh := S.trail_limit.comp (tendsto_id.prodMk (tendsto_const_nhds (x := center)))
    simpa only [comp_def,id,center,intercept,zero_add,sub_self,zero_mul,abs_zero,add_zero] using hh
  have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ((lowErr_limit S.V S.low.positive).add ((hh.pow 2).const_mul (S.K 1))).add
    ((ht.add (S.slack_limit.comp S.start_depth)).const_mul S.multiplier)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hu
  exact hu

theorem base_right (q : Param) (z : ℝ) :
    baseLeg S.J 1 (S.L.land S.J q 1 z) = lowLimit S.J+S.multiplier*S.mark q z := by
  have hp := S.low.positive
  rw [baseLeg,model,lowLimit,multiplier,mark,neg_one_mul,neg_neg]
  field_simp
  ring

theorem target_eq (c : ℝ) :
    S.target c = S.multiplier*(1-c)*Real.exp c := by
  unfold target intercept; ring

theorem target_cont : Continuous S.target := by unfold target intercept; fun_prop

variable {S}
namespace Window
variable (h : S.Window B ε c 0) (ho : S.Spaced B ε)
include h ho

theorem continuous : ContinuousAt (fun y => S.firstGap y ε) c :=
  (h.good (ho.order.1.trans ho.order.2).le).cont.comp (x := c)
    (f := fun y => ((y,ε^2,0),S.start ε)) (by fun_prop)

theorem first_estimate : |S.firstGap c ε-S.target c| ≤ S.error ε := by
  have hz := (ho.order.1.trans ho.order.2).le
  have hl := (S.low.out h.low (h.incoming hz)).2
  have hr := (h.toActive.right.data _ (h.right_end hz)).model
  dsimp only at hr
  rw [S.base_right,abs_zero,abs_of_nonneg (sq_nonneg ε),max_eq_left (sq_nonneg _)] at hr
  have hp : 1 ≤ S.initialDepth ε := by
    rw [initialDepth,le_div_iff₀ h.pos]; linarith only [h.small,S.margin.depth]
  have hh := h.toActive.mark_est hp (le_of_eq (S.start_eq ε))
  have ht := mul_le_mul_of_nonneg_left hh S.multiplier_pos.le
  rw [← abs_of_pos S.multiplier_pos,← abs_mul] at ht
  rw [abs_le] at hl hr ht ⊢
  unfold firstGap Law.gap target error
  dsimp only [enter,foot] at hl ⊢
  rw [abs_of_pos S.multiplier_pos] at ht
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,ht.1,ht.2]

end Window

end DH5.Three.Setup
end
