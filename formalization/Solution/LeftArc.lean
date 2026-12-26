module

public import Solution.LeftTime

/-! ### Inverting the left clock and bounding the rescaled height -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Left

open Chart Infinity
open Upper (height height_pos)
open LogSlope (rise value)

variable {p : Params} {C : Orbit} {t w s : ℝ} {x : ℝ → ℝ}

theorem arc (h : Outlet p C t w s) : ∃ x, Arc p C t s x := by
  let q := fun z => value C z - value C s
  have hd (u) (hu : u ∈ Icc t s) : ∀ᶠ v in 𝓝 u,
      HasDerivAt q (LogSlope.speed p C v) v ∧ 0 < LogSlope.speed p C v := by
    have hp : 0 < LogSlope.speed p C u := by
      rw [LogSlope.speed_eq h.orbit]; exact div_pos (h.inside hu) (LogSlope.gap_pos h.orbit u)
    filter_upwards [(LogSlope.speed_cont h.orbit).continuousAt.eventually (lt_mem_nhds hp)]
      with v hv
    exact ⟨(LogSlope.ode h.orbit v).sub_const _,hv⟩
  obtain ⟨hp,y,hy₀,hy₁,hy⟩ := invert_arc (F := LogSlope.speed p C) h.lt hd
  simp only [show q s = 0 from sub_self _,show q t = -T C t s by rw [T,neg_sub]]
    at hp hy₀ hy₁ hy
  have ha := pos_V h.orbit.2 s
  let x := fun z => Real.log (y (-z))
  refine ⟨x,neg_neg_iff_pos.mp hp,by simp [x,hy₁],by simp [x,hy₀],?_⟩
  intro z hz
  obtain ⟨hu,he,hd'⟩ := hy (-z) ⟨neg_le_neg hz.2,neg_nonpos.mpr hz.1⟩
  have hy' := h.t_pos.trans_le hu.1
  have hr : Real.exp (x z) = y (-z) := Real.exp_log hy'
  have hh : height (V C s) z = V C (y (-z)) := by
    rw [height,← congrArg Real.exp he]
    dsimp only [q,LogSlope.value]
    rw [Real.exp_sub,Real.exp_log ha,Real.exp_log (pos_V h.orbit.2 _)]
    field_simp
  have hg := h.inside hu
  have hwidth := (h.data ⟨hu.1,hu.2.trans (h.upper.trans (by norm_num))⟩ (h.before hu)).2
  have hA : A p (V C s) z (x z) = -LogSlope.width p C (y (-z))/
      (y (-z)*rise p (y (-z)) (V C (y (-z)))) := by
    rw [A,hr,hh]; rfl
  rw [hr,hA]
  refine ⟨hu,?_,?_,?_⟩
  · change 0 < rise p (Real.exp (x z)) (height (V C s) z)
    rwa [hr,hh]
  · exact ⟨(lt_div_iff₀ (mul_pos hy' hg)).mpr (by linarith only [hwidth.2]),
      div_neg_of_neg_of_pos (neg_neg_of_pos hwidth.1) (mul_pos hy' hg)⟩
  convert! (hd'.log hy'.ne').comp z (hasDerivAt_id' z).neg using 1
  rw [LogSlope.speed_eq h.orbit,inv_div]; ring

theorem offset_bound (h : Outlet p C t w s) (hx : Arc p C t s x)
    {z : ℝ} (hz : z ∈ Icc 0 (T C t s)) :
    |offset (V C s) z (x z)| ≤ w * Real.exp (-z/2) := by
  have hd : x 0 + 0/4 ≤ x z + z/4 := by
    apply inc_of_deriv (u := fun r => x r + r/4)
      (f := fun r => A p (V C s) r (x r) + 1/4) hz.1
    · rw [uIcc_of_le hz.1]
      exact fun r hr => (hx.data r ⟨hr.1,hr.2.trans hz.2⟩).2.2.2.add
        ((hasDerivAt_id' r).div_const _)
    rw [uIcc_of_le hz.1]
    intro r hr
    linarith only [(hx.data r ⟨hr.1,hr.2.trans hz.2⟩).2.2.1.1]
  have ha := height_pos (pos_V h.orbit.2 s) z
  rw [offset,abs_of_pos (div_pos ha (by positivity)),height,h.hit,div_le_iff₀ (by positivity)]
  have hh : s^2*Real.exp (-z) ≤ Real.exp (-z/2)*Real.exp (x z)^2 := by
    rw [hx.initial] at hd
    calc
      _ = Real.exp (Real.log s)^2*Real.exp (-z) := by rw [Real.exp_log h.s_pos]
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
        norm_num; linarith only [hd]
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh h.pos.le

end DH5.Left
end
