module

public import Solution.RampRates

/-! ### Uniform secant data on a fixed neighborhood of each end of the upper passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

abbrev RampData := (Param × ℝ) × ℝ

def home (j : ℝ) : RampData := ((center,0),atRoot j)
def patch (δ j : ℝ) (x : RampData) := dist x (home j) ≤ δ

theorem mem_patch {j δ s w : ℝ} {q : Param} :
    patch δ j ((q,w),s) ↔ (Close δ q ∧ |w| ≤ δ) ∧ |s-atRoot j| ≤ δ := by
  simp only [patch,home,Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero,close_dist]

structure BoundsAt (L : Law) (j M : ℝ) (x : RampData) : Prop where
  regular : 0 < L.U x.1.1 1 x.2 x.1.2
  sum : 0 < x.1.2+x.2
  main : ∃ d ∈ Icc (-2*L.rate j) (-(L.rate j/2)), HasDerivAt (L.remainder x.1) d x.2
  first : |basePart x.1 x.2| ≤ M
  rest : |L.remainder x.1 x.2| ≤ M

structure RampArea (L : Law) (j δ M : ℝ) : Prop where
  large : 1 < M
  small : 0 < δ
  slope : ∀ x, patch δ j x → L.BoundsAt j M x
  lip : ∀ x y, patch δ j x → patch δ j y →
    |uncurry L.remainder x-uncurry L.remainder y| ≤ M * dist x y ∧
    |uncurry basePart x-uncurry basePart y| ≤ M * dist x y

variable {L : Law} {j δ M : ℝ}

theorem area_at (hg : 0 < L.rate j) :
    ∀ᶠ y in (atTop : Filter ℝ) ×ˢ 𝓝 (home j,home j),
      L.BoundsAt j y.1 y.2.1 ∧
      |uncurry L.remainder y.2.1-uncurry L.remainder y.2.2| ≤ y.1 * dist y.2.1 y.2.2 ∧
      |uncurry basePart y.2.1-uncurry basePart y.2.2| ≤ y.1 * dist y.2.1 y.2.2 := by
  have hp : 0 < atRoot j := lt_of_lt_of_le (by norm_num [a]) (atRoot_mem j).1
  have hs : 0 < (home j).1.2+(home j).2 := by simpa [home]
  have hu : 0 < L.U (home j).1.1 1 (home j).2 (home j).1.2 := by simpa [home,U,center]
  have hc : Continuous (fun x : RampData => L.U x.1.1 1 x.2 x.1.2) := by unfold U P A B H; fun_prop
  have he : Continuous (fun x : RampData => x.1.2+x.2) := by fun_prop
  have hb : ContDiffAt ℝ 1 (uncurry basePart) (home j) := by
    unfold uncurry basePart
    apply ContDiffAt.div <;> first | exact hs.ne' | fun_prop
  have hr : ContDiffAt ℝ 1 (uncurry L.remainder) (home j) := by
    unfold uncurry remainder
    apply ContDiffAt.div
    · unfold D P Q A B H; fun_prop
    · unfold U P A B H; fun_prop
    exact (mul_pos hu hs).ne'
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 (home j,home j)
  have hx : Tendsto (fun y => y.2.1) l (𝓝 (home j)) := tendsto_snd.fst_nhds
  have hd := partial_near hr (rate_d L j)
    (by linarith : -2*L.rate j < -L.rate j) (by linarith : -L.rate j < -(L.rate j/2))
  filter_upwards [local_lip hr,local_lip hb,joint_bound hb.continuousAt tendsto_fst hx,
    joint_bound hr.continuousAt tendsto_fst hx,hx.eventually hd,
    ((hc.tendsto _).comp hx).eventually_const_lt hu,((he.tendsto _).comp hx).eventually_const_lt hs]
    with y hl hk h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨h₄,h₅,h₃,h₁,h₂⟩,hl,hk⟩

theorem area (hg : 0 < L.rate j) : ∃ δ M, L.RampArea j δ M := by
  obtain ⟨M,hM,hh⟩ := shrink (area_at hg) (Eventually.of_forall fun _ => trivial)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  have hu {x y : RampData} (hx : patch (r/2) j x) (hy : patch (r/2) j y) :=
    (h (y := (x,y)) (by rw [Prod.dist_eq]; exact (max_le hx hy).trans_lt (half_lt_self hr))).1
  exact ⟨r/2,M,hM,half_pos hr,fun x hx => (hu hx hx).1,fun x y hx hy => (hu hx hy).2⟩

end DH5.Three.Law
end
