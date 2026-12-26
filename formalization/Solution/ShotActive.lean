module

public import Solution.ShotSetup

/-! ### Uniform admissibility near the limiting coefficient data -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law

variable {k ε j : ℝ} {q : Param} (S : Setup k)

theorem basic : S.L.Basic := (S.ramp 1 (.inl rfl)).basic
theorem positive : 0 < S.L.h := S.basic.height
theorem γ (j : ℝ) (hj : sense j) : 0 < S.L.rate j := (S.ramp j hj).rate
theorem M_pos (j : ℝ) (hj : sense j) : 0 < S.M j := (S.ramp j hj).toRampArea.pos
theorem U_pos : 0 < S.U := one_pos.trans S.roof.large
theorem V_pos : 0 < S.V := one_pos.trans S.low.large
theorem K_pos (j : ℝ) (hj : sense j) : 0 < S.K j :=
  one_pos.trans (S.sections.self_of_nhds.1 _ hj).large
theorem Z_neg : S.J.Z < 0 := Real.exp_lt_one_iff.mp (S.cut.trans_lt (by norm_num))

structure Active (ε : ℝ) (q : Param) : Prop where
  low : S.L.LowZone S.κ S.ρ S.V ε q
  roof : S.L.RoofZone S.σ S.U (ε^2)
  close : Close S.σ q
  ramp : ∀ j, sense j → S.L.Ready j (S.δ j) (S.M j) q
  regular : ∀ j, sense j → S.L.SectionMap S.J q j (S.K j) (sectionSet S.J S.r j)
  entry : ∀ x ∈ leftSet, |S.L.leg S.J q (-1) x-1| ≤ S.ρ/4
  step : -1/ε < S.J.Z
  small : ε < 1
  root : |q.1| ≤ 2

theorem active :
    ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ 𝓝 center, z.2.2.1 = z.1^2 → S.Active z.1 z.2 := by
  have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using hh.pow 2,eventually_mem_nhdsWithin.mono fun _ h => sq_pos_of_pos h⟩
  have ha : Tendsto (fun e : ℝ => -1/e) (𝓝[>] 0) atBot := by
    simpa only [comp_def,neg_div,one_div] using! tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have h₁ := (S.ramp 1 (.inl rfl)).toRampArea.ready S.basic
  have h₂ := (S.ramp (-1) (.inr rfl)).toRampArea.ready S.basic
  have hn : ∀ᶠ q in 𝓝 center, |q.1| < 2 :=
    continuousAt_fst.abs.eventually_lt_const (by norm_num [center])
  have hx : ∀ᶠ q in 𝓝 center, Close S.σ q := (eventually_mem_set.mpr
    (Metric.ball_mem_nhds center S.roof.rad)).mono fun _ h => close_dist.mpr (Metric.mem_ball.mp h).le
  have he := ((ht.eventually S.roof.zone).and (ha.eventually (eventually_lt_atBot S.J.Z))).and
    (eventually_mem_nhdsWithin.and (hh.eventually_lt_const one_pos))
  filter_upwards [he.prod_mk (S.low.near.and (hx.and (h₁.and (h₂.and (hn.and S.sections)))))]
    with z hz heq
  obtain ⟨⟨⟨hr,hu⟩,hp,hv⟩,hl,hq,hi,hj,hb,hs,hg⟩ := hz
  have hm : 0 < z.2.2.1 := heq.symm ▸ sq_pos_of_pos hp
  refine ⟨hl z.1 hp heq,hr,hq,fun j ht => ?_,hs,hg,hu,hv,hb.le⟩
  rcases ht with rfl|rfl
  · exact hi hm
  exact hj hm

variable {S}

theorem Active.pos (h : S.Active ε q) : 0 < ε := h.low.pos

theorem Active.left (h : S.Active ε q) : S.L.SectionMap S.J q (-1) (S.K (-1)) leftSet := by
  simpa using h.regular (-1) (.inr rfl)

theorem Active.right (h : S.Active ε q) : S.L.SectionMap S.J q 1 (S.K 1) (rightSet S.J S.r) := by
  simpa using h.regular 1 (.inl rfl)

end DH5.Three.Setup
end
