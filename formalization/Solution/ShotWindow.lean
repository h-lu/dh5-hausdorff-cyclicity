module

public import Solution.ShotDepth

/-! ### One common depth and parameter rectangle for all the shots -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k B ε c d z : ℝ} (S : Setup k)

structure Window (B ε c d : ℝ) : Prop extends S.Active ε (c,ε^2,d) where
  deep : 1+4*S.U < B
  intercept_small : S.trail ε d + |intercept 0 c| + S.slack B ≤ S.r

theorem rectangle :
    ∃ B > 0, ∃ η > 0, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c d, |c-1| ≤ η → |d| ≤ η → S.Window B ε c d := by
  obtain ⟨B,hB,hb⟩ := ((eventually_gt_atTop (1+4*S.U)).and
    (S.slack_limit.eventually_lt_const (half_pos S.open_range))).exists
  obtain ⟨_,ha,_,hc,hh⟩ := eventually_prod_iff.mp
    (S.active.and (S.trail_limit.eventually_lt_const (half_pos S.open_range)))
  obtain ⟨r,hr,hu⟩ := close_radius hc
  have he : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨B,by linarith only [hB,S.U_pos],r,hr,?_⟩
  filter_upwards [ha,(he.pow 2).eventually_lt_const (show (0:ℝ)^2 < r by simpa)] with e hi hj
    c d h₁ h₂
  obtain ⟨hk,hl⟩ := hh hi (hu (c,e^2,d) ⟨h₁,by rw [abs_of_nonneg (sq_nonneg _ )]; exact hj.le,h₂⟩)
  exact ⟨hk rfl,hB,by dsimp only at hl; linarith only [hb,hl]⟩

variable {S}
namespace Window
variable (h : S.Window B ε c d)
include h

theorem big : 1 < B := by linarith only [h.deep,S.U_pos]

theorem right_end (hz : z ≤ -B/ε^2) :
    S.L.land S.J (c,ε^2,d) 1 z ∈ rightSet S.J S.r := by
  have hm := h.toActive.mark_est h.big.le hz
  have hp : 0 < S.L.land S.J (c,ε^2,d) 1 z := by
    obtain ⟨u,hu⟩ := (S.ramp 1 (.inl rfl)).path (h.ramp 1 (.inl rfl))
      ((h.toActive.depth h.big.le hz).trans h.step.le)
    have hh := hu.inside _ (right_mem_Icc.mpr hu.start)
    rw [atRoot,root_right] at hh
    rw [land,hu.path.exit]
    linarith only [(abs_le.mp hh).1,S.small]
  apply mem_right.mpr
  have he := le_mul_of_one_le_right
    (abs_nonneg (S.L.land S.J (c,ε^2,d) 1 z - reference S.J)) (Real.one_le_exp_iff.mpr hp.le)
  have hu : |S.mark (c,ε^2,d) z| ≤ S.r := by
    have ht := abs_sub_le (S.mark (c,ε^2,d) z) (intercept 0 c) 0
    rw [sub_zero,sub_zero] at ht
    linarith only [hm,h.intercept_small,ht]
  rw [mark,intercept,signed,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)] at hu
  refine he.trans ?_
  convert! hu using 3
  unfold reference; ring

theorem roof_info (hz : z ≤ -B/ε^2) :
    S.L.roof.Good 1 ((c,ε^2,d),-1,z) ∧
    |S.L.across (c,ε^2,d) z-z| ≤ 4*S.U/ε^2 ∧
    |S.L.across (c,ε^2,d) z-S.L.across (c,ε^2,0) z| ≤ S.U*|d| / ε^2*Real.exp 2 :=
  h.roof.cross h.close (hz.trans (div_le_div_of_nonneg_right
    (neg_le_neg h.deep.le) (sq_nonneg _)))

theorem left_start (hz : z ≤ -B/ε^2) : S.L.across (c,ε^2,d) z < S.J.Z := by
  have he := h.pos
  have hh := (abs_le.mp (h.roof_info hz).2.1).2
  have hl : S.L.across (c,ε^2,d) z ≤ -1/ε^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos he)] at hh hz ⊢
    linarith only [h.deep,hh,hz]
  exact (h.toActive.depth le_rfl hl).trans_lt h.step

theorem left_end (hz : z ≤ -B/ε^2) :
    S.L.land S.J (c,ε^2,d) (-1) (S.L.across (c,ε^2,d) z) ∈ leftSet := by
  obtain ⟨u,hu⟩ := (S.ramp (-1) (.inr rfl)).path (h.ramp (-1) (.inr rfl)) (h.left_start hz).le
  have hh := hu.inside _ (right_mem_Icc.mpr hu.start)
  rw [atRoot,root_left,a] at hh
  rw [land,hu.path.exit]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,S.small]

theorem incoming (hz : z ≤ -B/ε^2) :
    |S.L.enter S.J (c,ε^2,d) z-1| ≤ S.ρ/4 := h.entry _ (h.left_end hz)

theorem good (hz : z ≤ -B/ε^2) : S.L.Good S.J (c,ε^2,d) z := by
  have hi := (h.toActive.depth h.big.le hz).trans_lt h.step
  obtain ⟨_,hr⟩ := (S.ramp 1 (.inl rfl)).path (h.ramp 1 (.inl rfl)) hi.le
  obtain ⟨_,hl⟩ := (S.ramp (-1) (.inr rfl)).path (h.ramp (-1) (.inr rfl)) (h.left_start hz).le
  exact ⟨S.positive,S.low.positive,(h.roof_info hz).1,
    ⟨hi,hr.path.good,(h.toActive.right.data _ (h.right_end hz)).good⟩,
    ⟨h.left_start hz,hl.path.good,(h.toActive.left.data _ (h.left_end hz)).good⟩,
    (S.low.out h.low (h.incoming hz)).1⟩

end Window

end DH5.Three.Setup
end
