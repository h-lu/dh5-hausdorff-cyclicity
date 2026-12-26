module

public import Solution.Visiting

/-! ### Real-time interpretation of a scalar passage with a moving endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

variable {U : Set Point} {X : QuadField} {F σ φ : Eqn} {a T x : ℝ}
  {τ : ℝ → ℝ} {Z : ChartMap}

theorem compact_moving {α : Type*} [TopologicalSpace α] {z : α} {u v : α → ℝ}
    {P : α → ℝ → Prop} (hu : ContinuousAt u z) (hv : ContinuousAt v z)
    (h : ∀ t ∈ uIcc (u z) (v z), ∀ᶠ p : α × ℝ in 𝓝 (z,t), P p.1 p.2) :
    ∀ᶠ s in 𝓝 z, ∀ t ∈ uIcc (u s) (v s), P s t := by
  let L := fun s (t : ℝ) => AffineMap.lineMap (u s) (v s) t
  have ht : ∀ᶠ s in 𝓝 z, ∀ t ∈ Icc (0:ℝ) 1, P s (L s t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hm : L z t ∈ uIcc (u z) (v z) := by
      rw [← segment_eq_uIcc,segment_eq_image_lineMap]
      exact ⟨t,ht,rfl⟩
    have hc : ContinuousAt (fun p : α × ℝ => (p.1,L p.1 p.2)) (z,t) := by
      simp only [L,AffineMap.lineMap_apply_module',smul_eq_mul]
      exact continuousAt_fst.prodMk ((continuousAt_snd.mul
        ((hv.comp continuousAt_fst).sub (hu.comp continuousAt_fst))).add (hu.comp continuousAt_fst))
    exact hc.eventually (h _ hm)
  filter_upwards [ht] with s hs t hm
  rw [← segment_eq_uIcc,segment_eq_image_lineMap] at hm
  obtain ⟨r,hr,rfl⟩ := hm
  exact hs r hr

theorem Frame.moving (h : Frame X F σ Z U) (hf : Visit F a T x φ) (ht : Arrive φ T x τ)
    (hm : ∀ t ∈ uIcc a T, (t,φ t x) ∈ U)
    (hp : ∀ t ∈ uIcc a T, 0 < (T-a)*σ t (φ t x)) :
    Route X (Z a) (fun t => Z t (φ T x)) x τ := by
  have hc (t) (hi : t ∈ uIcc a T) :
      ContinuousAt (fun z : Point => (z.2,φ z.2 z.1)) (x,t) :=
    continuousAt_snd.prodMk ((hf.smooth _ hi).continuousAt.comp (x := (x,t))
      (g := uncurry φ) (f := fun z : Point => (z.2,z.1)) (continuousAt_snd.prodMk continuousAt_fst))
  have he (t) (hi : t ∈ uIcc a T) :
      ContinuousAt (fun z : Point => (τ z.1-a)*σ z.2 (φ z.2 z.1)) (x,t) :=
    ((ht.1.continuousAt.comp continuousAt_fst).sub continuousAt_const).mul
      ((h.rate.continuousAt (h.opened.mem_nhds (hm t hi))).comp
        (x := (x,t)) (f := fun z : Point => (z.2,φ z.2 z.1)) (hc t hi))
  have hl : ContinuousOn (fun r => (τ x-a)*σ r (φ r x)) (uIcc a T) := by
    intro t hi
    exact ((he t hi).comp (x := t) (f := fun r => (x,r))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hl
  have hv : ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc a (τ z), (t,φ t z) ∈ U ∧
      (τ z-a)*σ t (φ t z) ∈ Ioo 0 (K+1) := by
    apply compact_moving (u := fun _ => a) continuousAt_const ht.1.continuousAt
    rw [ht.2.1]
    intro t hi
    have hb : (τ x-a)*σ t (φ t x) < K+1 :=
      lt_of_le_of_lt ((le_abs_self _).trans (hK t hi)) (lt_add_one _)
    have hn : 0 < (τ x-a)*σ t (φ t x) := by rw [ht.2.1]; exact hp t hi
    exact ((hc t hi).eventually (eventually_mem_set.mpr (h.opened.mem_nhds (hm t hi)))).and
      ((he t hi).eventually (eventually_mem_set.mpr (Ioo_mem_nhds hn hb)))
  have hg : Tendsto (fun z => (τ z,z)) (𝓝 x) (𝓝 (T,x)) := by
    rw [← ht.2.1]; exact ht.1.continuousAt.tendsto.prodMk_nhds tendsto_id
  refine ⟨ht.1,K+1,?_⟩
  filter_upwards [hg.eventually hf.span,hf.start,hv,ht.2.2] with z hz hz₀ hw hz₁
  have hσ : ContinuousOn (fun t => σ t (φ t z)) (uIcc a (τ z)) :=
    h.rate.comp (continuousOn_id.prodMk (fun _ hi =>
      (hz _ hi).continuousAt.continuousWithinAt)) (fun _ hi => (hw _ hi).1)
  have h' := travel_clock (A := fun t => Z t (φ t z)) hσ (fun t hi => (hw t hi).2.1)
    (fun t hi => (hw t hi).2.2.le) (fun t hi => h.equation (hw t hi).1 (hz t hi))
  rwa [hz₀,hz₁] at h'

end DH5.Scalar
end
