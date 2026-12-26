module

public import Solution.CubicBarrier

/-! ### Physical section maps and their two derivatives along a scalar graph -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open intervalIntegral

structure Effect (X : QuadField) (Z : ChartMap) (a b : ℝ) (u g h f : ℝ → ℝ) : Prop where
  route : Route X (Z a) (Z b) (u a) f
  endpoint : f (u a) = u b
  first : deriv f (u a) = Real.exp (∫ t in a..b, g t)
  second : bend f (u a) = ∫ t in a..b, h t * Real.exp (∫ s in a..t, g s)
  cont : ContinuousOn g (uIcc a b)
  cont₂ : ContinuousOn h (uIcc a b)

variable {X : QuadField} {Z : ChartMap} {a b : ℝ} {u g h f : ℝ → ℝ}
  {F G H σ : Eqn} {U : Set Point}

theorem Effect.pos (he : Effect X Z a b u g h f) : 0 < deriv f (u a) := by
  rw [he.first]; exact Real.exp_pos _

theorem effects (hf : Frame X F σ Z U) (ho : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hu : Trace U F (min a b) (max a b) u)
    (hp : ∀ t ∈ uIcc a b, 0 < (b-a)*σ t (u t))
    (hg : ∀ t ∈ uIcc a b, ∀ᶠ z in 𝓝 (u t), HasDerivAt (F t) (G t z) z)
    (hh : ∀ t ∈ uIcc a b, HasDerivAt (G t) (H t (u t)) (u t)) :
    Effect X Z a b u (fun t => G t (u t)) (fun t => H t (u t)) (transfer F a b) := by
  obtain ⟨φ,hφ,he,ht⟩ := hu.germ hf.opened ho
  have hr := hf.route hφ (fun t hi => by rw [he _ hi]; exact (hu t hi).1)
    (fun t hi => by rw [he _ hi]; exact hp _ hi)
  have hd : Partials F G H a b (u a) φ :=
    ⟨fun t hi => by rw [he _ hi]; exact hg _ hi,fun t hi => by rw [he _ hi]; exact hh _ hi⟩
  have hc : ContinuousOn (fun t => G t (u t)) (uIcc a b) ∧
      ContinuousOn (fun t => H t (u t)) (uIcc a b) := by
    have hc' (t) (hi : t ∈ uIcc a b) : ContDiffAt ℝ 3 (uncurry F) (t,u t) :=
      (hf.opened.contDiffOn_iff.mp ho (hu _ hi).1).of_le
        (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
    have hy (t) (hi : t ∈ uIcc a b) : ContinuousAt (fun s => (s,u s)) t :=
      continuousAt_id.prodMk (hu _ hi).2.continuousAt
    have hg' (t) (hi : t ∈ uIcc a b) : G t =ᶠ[𝓝 (u t)] part F t :=
      (hg _ hi).mono fun _ hz => hz.deriv.symm
    constructor
    · apply ContinuousOn.congr (f := fun t => part F t (u t))
      · intro t hi
        exact ((partial_smooth (n := 2) (hc' t hi)).continuousAt.comp
          (x := t) (f := fun s => (s,u s)) (hy t hi)).continuousWithinAt
      exact fun t hi => (hg' t hi).eq_of_nhds
    apply ContinuousOn.congr (f := fun t => part (part F) t (u t))
    · intro t hi
      exact ((partial_smooth (n := 1) (partial_smooth (n := 2) (hc' t hi))).continuousAt.comp
        (x := t) (f := fun s => (s,u s)) (hy t hi)).continuousWithinAt
    exact fun t hi => (hh t hi).deriv.symm.trans (hg' t hi).deriv_eq
  have hcg : ContinuousOn (fun t => G t (φ t (u a))) (uIcc a b) :=
    hc.1.congr (fun t hi => by rw [he _ hi])
  have hch : ContinuousOn (fun t => H t (φ t (u a))) (uIcc a b) :=
    hc.2.congr (fun t hi => by rw [he _ hi])
  have hi (t) (hs : t ∈ uIcc a b) :
      (∫ r in a..t, G r (φ r (u a))) = ∫ r in a..t, G r (u r) :=
    integral_congr fun r ht' => by rw [he _ (uIcc_subset_uIcc_left hs ht')]
  refine ⟨hr.reparam (g := id) contDiffAt_id rfl (hr.1.congr_of_eventuallyEq ht)
    (Eventually.of_forall fun _ => rfl) (ht.mono fun _ h => congrArg _ h),
    ht.eq_of_nhds.trans (he _ right_mem_uIcc),?_,?_,hc.1,hc.2⟩
  · exact ht.deriv_eq.trans ((hφ.d_eq hd hcg right_mem_uIcc).trans
      (congrArg _ (hi _ right_mem_uIcc)))
  rw [bend,dd,ht.deriv.deriv_eq,ht.deriv_eq]
  apply (hφ.dd_eq hd hcg hch).trans
  exact integral_congr fun t hs => by rw [he _ hs,hi _ hs]

end DH5.Scalar
end
