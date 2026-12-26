module

public import Solution.Comparison

/-! ### Restoring physical time along changes of independent variable -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {A : ℝ → Point} {a b K : ℝ} {τ : ℝ → ℝ}

theorem clock_bound (hc : ContinuousOn τ DRR.Scalar.T)
    (hp : ∀ t ∈ DRR.Scalar.T, 0 < τ t) (hk : ∀ t ∈ DRR.Scalar.T, τ t ≤ K)
    (hd : ∀ t ∈ DRR.Scalar.T, HasDerivAt A (τ t • X.eval (A t)) t) :
    Via X (A 0) (A 1) K := by
  obtain ⟨φ,h₀,hφ⟩ := DRR.clock_exists hc hp
  have h₁ : 0 < φ 1 := h₀ ▸ φ.strictMono zero_lt_one
  have hb : φ 1 ≤ K := by
    have hr := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := τ) (fun t ht => (hφ t ht).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs,abs_of_pos (hp t ht)]; exact hk t ht)
      (convex_Icc _ _) DRR.Scalar.zero_T DRR.Scalar.one_T
    simpa only [h₀,sub_zero,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos h₁] using hr
  refine ⟨φ 1,hb,h₁,A ∘ φ.symm,?_,?_,by simp⟩
  · intro t ht
    have hm : φ.symm t ∈ DRR.Scalar.T :=
      ⟨φ.le_symm_apply.mpr (h₀.symm ▸ ht.1),φ.symm_apply_le.mpr ht.2⟩
    have hn := (hp _ hm).ne'
    have hi := HasDerivAt.of_local_left_inverse (φ.symm.continuous.continuousAt (x := t))
      (hφ _ hm) hn (Eventually.of_forall φ.apply_symm_apply)
    simpa only [comp_apply,inv_smul_smul₀ hn] using (hd _ hm).scomp t hi
  simp [show φ.symm 0 = 0 from (φ.symm_apply_eq.mpr h₀.symm)]

theorem travel_clock (hc : ContinuousOn τ (uIcc a b))
    (hp : ∀ t ∈ uIcc a b, 0 < (b-a)*τ t) (hk : ∀ t ∈ uIcc a b, (b-a)*τ t ≤ K)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt A (τ t • X.eval (A t)) t) :
    Via X (A a) (A b) K := by
  let s := fun t => t*(b-a)+a
  have hs : MapsTo s DRR.Scalar.T (uIcc a b) := fun t ht => by
    rw [← segment_eq_uIcc,segment_eq_image_lineMap]
    exact ⟨t,ht,rfl⟩
  have hr : ContinuousOn (fun t => (b-a)*τ (s t)) DRR.Scalar.T :=
    continuousOn_const.mul (hc.comp (by unfold s; fun_prop) hs)
  have hv (t) (ht : t ∈ DRR.Scalar.T) :
      HasDerivAt (A ∘ s) (((b-a)*τ (s t)) • X.eval ((A ∘ s) t)) t := by
    have h : HasDerivAt s (b-a) t := by
      simpa only [one_mul] using! ((hasDerivAt_id' t).mul_const (b-a)).add_const a
    rw [mul_smul]
    exact (hd _ (hs ht)).scomp t h
  simpa [s] using clock_bound hr (fun _ ht => hp _ (hs ht)) (fun _ ht => hk _ (hs ht)) hv

namespace Scalar

abbrev ChartMap := ℝ → ℝ → Point

/-- Scalar coordinates and the physical time derivative per unit of chart time. -/
structure Frame (X : QuadField) (F σ : Eqn) (Z : ChartMap) (U : Set Point) : Prop where
  opened : IsOpen U
  rate : ContinuousOn (uncurry σ) U
  equation : ∀ {u : ℝ → ℝ} {t}, (t,u t) ∈ U → HasDerivAt u (F t (u t)) t →
    HasDerivAt (fun s => Z s (u s)) (σ t (u t) • X.eval (Z t (u t))) t

variable {F σ φ : Eqn} {Z : ChartMap} {U : Set Point} {x : ℝ}

theorem Frame.route (h : Frame X F σ Z U) (hf : Passage F a b x φ)
    (hm : ∀ t ∈ uIcc a b, (t,φ t x) ∈ U)
    (hp : ∀ t ∈ uIcc a b, 0 < (b-a)*σ t (φ t x)) :
    Route X (Z a) (Z b) x (φ b) := by
  have hc (t) (ht : t ∈ uIcc a b) :
      ContinuousAt (fun z : Point => (b-a)*σ z.2 (φ z.2 z.1)) (x,t) := by
    have hw : ContinuousAt (fun z : Point => (z.2,φ z.2 z.1)) (x,t) :=
      continuousAt_snd.prodMk ((hf.smooth _ ht).continuousAt.comp (x := (x,t))
        (g := uncurry φ) (f := fun z : Point => (z.2,z.1)) (continuousAt_snd.prodMk continuousAt_fst))
    exact continuousAt_const.mul ((h.rate.continuousAt (h.opened.mem_nhds (hm t ht))).comp
      (x := (x,t)) (f := fun z : Point => (z.2,φ z.2 z.1)) hw)
  have he (t) (ht : t ∈ uIcc a b) : ContinuousAt (fun r => (b-a)*σ r (φ r x)) t :=
    (hc t ht).comp (x := t) (f := fun r => (x,r)) (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (show ContinuousOn (fun r => (b-a)*σ r (φ r x)) (uIcc a b) from
      fun t ht => (he t ht).continuousWithinAt)
  have hv : ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc a b, (t,φ t z) ∈ U ∧ (b-a)*σ t (φ t z) ∈ Ioo 0 (K+1) := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    have hw : ContinuousAt (fun z : Point => (z.2,φ z.2 z.1)) (x,t) :=
      continuousAt_snd.prodMk ((hf.smooth _ ht).continuousAt.comp (x := (x,t))
        (g := uncurry φ) (f := fun z : Point => (z.2,z.1)) (continuousAt_snd.prodMk continuousAt_fst))
    have hb : (b-a)*σ t (φ t x) < K+1 :=
      lt_of_le_of_lt ((le_abs_self _).trans (hK t ht)) (lt_add_one _)
    exact (hw.eventually (eventually_mem_set.mpr (h.opened.mem_nhds (hm t ht)))).and
      ((hc t ht).eventually (eventually_mem_set.mpr (Ioo_mem_nhds (hp t ht) hb)))
  refine ⟨(hf.transition right_mem_uIcc).of_le (by norm_num),K+1,?_⟩
  filter_upwards [hf.nearby,hf.start,hv] with z hz hz₀ hw
  have hσ : ContinuousOn (fun t => σ t (φ t z)) (uIcc a b) :=
    h.rate.comp (continuousOn_id.prodMk (fun _ ht =>
      (hz _ ht).continuousAt.continuousWithinAt)) (fun _ ht => (hw _ ht).1)
  have h' := travel_clock (A := fun t => Z t (φ t z)) hσ (fun t ht => (hw t ht).2.1)
    (fun t ht => (hw t ht).2.2.le) (fun t ht => h.equation (hw t ht).1 (hz t ht))
  rwa [hz₀] at h'

end Scalar
end DH5
end
