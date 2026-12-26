module

public import Solution.Depart

/-! ### Physical travel from a moving section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

variable {U : Set Point} {X : QuadField} {F σ φ : Eqn} {a T x : ℝ}
  {j z : ℝ → ℝ} {Z : ChartMap}

theorem Frame.leave (h : Frame X F σ Z U) (hf : Visit F a T x φ) (hz : Depart φ T x j z)
    (hm : ∀ t ∈ uIcc a T, (t,φ t x) ∈ U)
    (hp : ∀ t ∈ uIcc a T, 0 < (a-T)*σ t (φ t x)) :
    Route X (fun t => Z t (j t)) (Z a) T z := by
  have hc (t) (hi : t ∈ uIcc a T) :
      ContinuousAt (fun w : Point => (w.2,φ w.2 (z w.1))) (T,t) := by
    have hl : ContinuousAt (fun w : Point => (w.2,z w.1)) (T,t) :=
      continuousAt_snd.prodMk (hz.smooth.continuousAt.comp continuousAt_fst)
    have ht : ContinuousAt (uncurry φ) (t,z T) := by
      rw [hz.end_eq]; exact (hf.smooth t hi).continuousAt
    exact continuousAt_snd.prodMk (ht.comp (x := (T,t)) (f := fun w : Point => (w.2,z w.1)) hl)
  have hu (t) (hi : t ∈ uIcc a T) : (t,φ t (z T)) ∈ U := by
    rw [hz.end_eq]; exact hm t hi
  have he (t) (hi : t ∈ uIcc a T) :
      ContinuousAt (fun w : Point => (a-w.1)*σ w.2 (φ w.2 (z w.1))) (T,t) :=
    (continuousAt_const.sub continuousAt_fst).mul
      ((h.rate.continuousAt (h.opened.mem_nhds (hu t hi))).comp
        (x := (T,t)) (f := fun w : Point => (w.2,φ w.2 (z w.1))) (hc t hi))
  have hl : ContinuousOn (fun r => (a-T)*σ r (φ r (z T))) (uIcc a T) := by
    intro t hi
    exact ((he t hi).comp (x := t) (f := fun r => (T,r))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hl
  have hv : ∀ᶠ w in 𝓝 T, ∀ t ∈ uIcc a w, (t,φ t (z w)) ∈ U ∧
      (a-w)*σ t (φ t (z w)) ∈ Ioo 0 (K+1) := by
    apply compact_moving (u := fun _ => a) (v := id) continuousAt_const continuousAt_id
    intro t hi
    have hb : (a-T)*σ t (φ t (z T)) < K+1 :=
      lt_of_le_of_lt ((le_abs_self _).trans (hK t hi)) (lt_add_one _)
    have hn : 0 < (a-T)*σ t (φ t (z T)) := by rw [hz.end_eq]; exact hp t hi
    exact ((hc t hi).eventually (eventually_mem_set.mpr (h.opened.mem_nhds (hu t hi)))).and
      ((he t hi).eventually (eventually_mem_set.mpr (Ioo_mem_nhds hn hb)))
  have ht : Tendsto z (𝓝 T) (𝓝 x) := hz.end_eq ▸ hz.smooth.continuousAt.tendsto
  have hg : Tendsto (fun t => (t,z t)) (𝓝 T) (𝓝 (T,x)) := tendsto_id.prodMk_nhds ht
  refine ⟨hz.smooth,K+1,?_⟩
  filter_upwards [hg.eventually hf.span,ht.eventually hf.start,hv,hz.match_eq]
    with w hw hw₀ hb hw₁
  change ∀ t ∈ uIcc a w, HasDerivAt (fun s => φ s (z w)) (F t (φ t (z w))) t at hw
  rw [uIcc_comm] at hw hb
  have hσ : ContinuousOn (fun t => σ t (φ t (z w))) (uIcc w a) :=
    h.rate.comp (continuousOn_id.prodMk (fun _ hi =>
      (hw _ hi).continuousAt.continuousWithinAt)) (fun _ hi => (hb _ hi).1)
  have h' := travel_clock (A := fun t => Z t (φ t (z w))) hσ (fun t hi => (hb t hi).2.1)
    (fun t hi => (hb t hi).2.2.le) (fun t hi => h.equation (hb t hi).1 (hw t hi))
  rwa [hw₀,hw₁] at h'

end DH5.Scalar
end
