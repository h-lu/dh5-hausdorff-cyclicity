module

public import Solution.Bottleneck

/-! ### Uniform estimates in the compact lower chart for an arbitrary rate margin -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

namespace Low

abbrev Arg := Point × Param × ℝ × ℝ
def baseArg : Arg := (origin,center,0,1)
def place (p : Arg) (r : ℝ) : Data × ℝ := ((p.1,p.2.1,p.2.2.1,r),p.2.2.2)

structure Test (κ M : ℝ) (x y : Arg) (r : ℝ) : Prop where
  positive : 0 < uncurry den (place x r)
  slope : ∃ d ∈ Icc (-κ) (-(1/2)), HasDerivAt (speed (place x r).1) d (place x r).2
  error_size : |uncurry error (place x r)| ≤ M
  change : |uncurry speed (place x r)-uncurry speed (place y r)| ≤ M * dist x y

variable {κ δ M : ℝ}

theorem dist_eq (x y : Arg) (r : ℝ) : dist (place x r) (place y r) = dist x y := by
  simp only [place,Prod.dist_eq,dist_self,Real.dist_eq]
  rw [max_eq_left (abs_nonneg (x.2.2.1-y.2.2.1))]
  simp only [max_assoc]

theorem tests (hk : 1 < κ) :
    ∃ M, 1 < M ∧ ∀ᶠ p in 𝓝 (baseArg,baseArg), ∀ r ∈ Icc (0:ℝ) 1, Test κ M p.1 p.2 r := by
  apply uniform_bound isCompact_Icc
  intro r _
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 ((baseArg,baseArg),r)
  have hc : Continuous (uncurry place) := by unfold uncurry place; fun_prop
  have hx : Tendsto (fun y => place y.2.1.1 y.2.2) l (𝓝 (atScale r,1)) :=
    (hc.tendsto (baseArg,r)).comp (f := fun y : ℝ × (Arg × Arg) × ℝ => (y.2.1.1,y.2.2))
      (tendsto_snd.fst_nhds.fst_nhds.prodMk_nhds tendsto_snd.snd_nhds)
  have hy : Tendsto (fun y => place y.2.1.2 y.2.2) l (𝓝 (atScale r,1)) :=
    (hc.tendsto (baseArg,r)).comp (f := fun y : ℝ × (Arg × Arg) × ℝ => (y.2.1.2,y.2.2))
      (tendsto_snd.fst_nhds.snd_nhds.prodMk_nhds tendsto_snd.snd_nhds)
  have hd : 0 < uncurry den (atScale r,1) := by simp [den_at]
  have hs := partial_near (speed_reg r) (speed_d r) (neg_lt_neg hk) (by norm_num : (-1:ℝ) < -(1/2))
  filter_upwards [((den_cont.tendsto _).comp hx).eventually_const_lt hd,
    hx.eventually hs,joint_bound (error_cont r) tendsto_fst hx,
    joint_lip (speed_reg r) tendsto_fst hx hy] with y ha hb hd' he
  exact ⟨ha,hb,hd',by rwa [dist_eq] at he⟩

end Low

namespace Law

structure LowBound (L : Law) (κ δ M : ℝ) : Prop where
  rate : 1 < κ
  small : 0 < δ
  tiny : δ ≤ 1/4
  large : 1 < M
  test : ∀ c e d t w r, Close δ (c,e,d) → |t| ≤ δ → |w-1| ≤ δ → r ∈ Icc (0:ℝ) 1 →
    0 < L.lowDen (c,e,d) t r w ∧
    (∃ α ∈ Icc (-κ) (-(1/2)), HasDerivAt (L.lowRate (c,e,d) t r) α w) ∧
    |L.lowError (c,e,d) t r w| ≤ M ∧
    |L.lowRate (c,e,d) t r w-L.lowRate (c,e,0) t r w| ≤ M*|d|

open Low in
theorem low_bound {κ : ℝ} (hk : 1 < κ) :
    ∃ δ > 0, ∃ M, ∀ L : Law, |L.b-a| ≤ δ → |L.τ| ≤ δ → L.LowBound κ δ M := by
  obtain ⟨M,hM,hh⟩ := tests hk
  obtain ⟨s,hs,h₁⟩ := Metric.eventually_nhds_iff.mp hh
  let δ := min (1/4) (s/2)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,M,fun L hb hτ => ⟨hk,hd,min_le_left _ _,hM,?_⟩⟩
  intro c e d t w r hq ht hw hr
  let x := fun v : ℝ => ((L.b,L.τ),(c,e,v),t,w)
  have hv (v : ℝ) (hy : Close δ (c,e,v)) : dist (x v) baseArg ≤ δ := by
    rw [baseArg,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff,max_le_iff]
    exact ⟨⟨by simpa [origin,Real.dist_eq],by simpa [origin,Real.dist_eq]⟩,close_dist.mp hy,
      by simpa [x,Prod.dist_eq,Real.dist_eq,max_le_iff] using And.intro ht hw⟩
  have h₂ := h₁ (y := (x d,x 0)) (by
    rw [Prod.dist_eq]; exact ((max_le (hv _ hq) (hv _ hq.flat)).trans (min_le_right _ _)).trans_lt
      (half_lt_self hs)) r hr
  have hm : dist (x d) (x 0) = |d| := by simp [x,Prod.dist_eq]
  refine ⟨h₂.positive,h₂.slope,h₂.error_size,?_⟩
  rw [← hm]
  exact h₂.change

end Law

end DH5.Three
end
