module

public import Solution.SpinSlopes

/-! ### Local solution of the orbit equation with the south radius as parameter -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {m p : Point} {σ β : ℝ} {C : Orbit}

theorem oriented.chart (hs : sense σ) (hz : X.eval m = 0)
    (ho : oriented (spin X σ β) m σ C) (hp : p ∈ C)
    (hb : floquetMultiplier (spin X σ β) C = 1 → Bent (spin X σ β) m C) :
    ∃ f, f 0 = β ∧ C2 f 0 ∧ ∀ᶠ s in 𝓝 (0:ℝ),
      Sides (floquetMultiplier (spin X σ β) C) 0 β s (f s) ∧
      ∃ D, oriented (spin X σ (f s)) m σ D ∧ sectionPoint m p s ∈ D := by
  obtain ⟨P,τ,r,T,h⟩ := oriented.section hs ho hp
  have hr : Return (spin X σ β) C p (p-m) (P β) := ⟨T,τ β,r,h.ret⟩
  let F := fun s z => disp (P z) s
  have hc : ContDiffAt ℝ 2 (uncurry F) (0,β) :=
    (h.map.comp (f := Prod.swap) (0,β) (contDiffAt_snd.prodMk contDiffAt_fst)).sub contDiffAt_fst
  obtain ⟨f,hf,hc',he⟩ := implicit_decreasing hc (by simp [F,disp,hr.fixed]) h.dec
  have ht : Tendsto f (𝓝 0) (𝓝 β) := hf ▸ hc'.continuousAt.tendsto
  have hp' : Continuous (sectionPoint m p) := by unfold sectionPoint; fun_prop
  have hu : Tendsto (sectionPoint m p) (𝓝 0) (𝓝 p) := by
    simpa [sectionPoint] using hp'.tendsto 0
  have hv := (((spin_cont X σ).tendsto β).comp ht).prodMk_nhds hu
  refine ⟨f,hf,hc',?_⟩
  filter_upwards [he,hr.sides hb,(ht.prodMk_nhds tendsto_id).eventually h.hit,
    hv.eventually (ho.nearby hp)] with s he' hh hh' ht'
  refine ⟨hh.map id id he'.2.1 he'.2.2,?_⟩
  by_cases hn : s = 0
  · subst s; exact ⟨C,by rwa [hf],by simpa [sectionPoint]⟩
  obtain ⟨hs',_,ht'',u,hd,h₀,h₁,hno⟩ := hh'
  have hg : P (f s) s = s := sub_eq_zero.mp he'.1
  change u (τ (f s) s) = sectionPoint m p (P (f s) s) at h₁
  rw [hg] at h₁
  have hpm : p-m ≠ 0 := sub_ne_zero.mpr (fun he => ho.1.2.1 (he ▸ hp))
  obtain ⟨v,hv,hw,_⟩ := periodicOrbit_of_return_segment ht'' hn hs' hpm hd h₀ h₁ hno
  have hi : sectionPoint m p s ∈ range v := hw.symm ▸
    (show sectionPoint m p s ∈ u '' Icc 0 (τ (f s) s) from ⟨0,⟨le_rfl,ht''.le⟩,h₀⟩)
  exact ⟨_,ht' (rotated_zero hz _) _ hv hi,hi⟩

theorem oriented.graph (hs : sense σ) (hz : X.eval m = 0)
    (ho : oriented (spin X σ β) m σ C)
    (hb : floquetMultiplier (spin X σ β) C = 1 → Bent (spin X σ β) m C) :
    ∃ g, g (span C m) = β ∧ ContinuousAt g (span C m) ∧ ∀ᶠ a in 𝓝 (span C m),
      Sides (floquetMultiplier (spin X σ β) C) (span C m) β a (g a) ∧
      ∃ D, oriented (spin X σ (g a)) m σ D ∧ span D m = a := by
  obtain ⟨f,hf,hc,hh⟩ := oriented.chart hs hz ho ho.1.south_point hb
  let x := span C m
  have hx : 0 < x := ho.1.span_pos
  let s := fun a => (a-x)/x
  have h₀ : s x = 0 := by simp [s]
  have hs' : Continuous s := by unfold s; fun_prop
  have ht : Tendsto s (𝓝 x) (𝓝 0) := by simpa only [h₀] using hs'.tendsto x
  have hu : Tendsto f (𝓝 0) (𝓝 β) := hf ▸ hc.continuousAt.tendsto
  have he : (f ∘ s) x = β := by simp only [comp_apply,h₀,hf]
  refine ⟨f ∘ s,he,show Tendsto _ (𝓝 x) (𝓝 ((f ∘ s) x)) by rw [he]; exact hu.comp ht,?_⟩
  filter_upwards [ht.eventually hh,lt_mem_nhds hx] with a ha hp
  obtain ⟨hv,D,hd,hh⟩ := ha
  have he' : sectionPoint m (m+span C m • down) (s a) = m+a • down := by
    change sectionPoint m (m+x • down) _ = _
    rw [sectionPoint,add_sub_cancel_left,smul_smul,show s a*x = a-x from div_mul_cancel₀ _ hx.ne',
      add_assoc,← add_smul,add_sub_cancel]
  rw [he'] at hh
  exact ⟨hv.map (fun h => div_neg_of_neg_of_pos (sub_neg.mpr h) hx)
    (fun h => div_pos (sub_pos.mpr h) hx) id id,D,hd,radial_eq hd.1 hp hh⟩

end DH5
end
