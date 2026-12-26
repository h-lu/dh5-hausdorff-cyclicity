module

public import Solution.LegLimit

/-! ### Local control near a compact limiting regular trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {J : Cuts} {q : Param} {κ δ M x j : ℝ}

structure Controlled (L : Law) (J : Cuts) (j M : ℝ) (p : Param × ℝ) : Prop where
  good : L.GoodLeg J p.1 j p.2
  slope : ∃ d, HasDerivAt (L.leg J p.1 j) d p.2 ∧ 1/M ≤ j*d ∧ j*d ≤ M
  tilt : |L.leg J p.1 j p.2-L.leg J (p.1.1,p.1.2.1,0) j p.2| ≤ M*|p.1.2.2|
  model : |L.leg J p.1 j p.2-baseLeg J j p.2| ≤ M*max |p.1.2.1| |p.1.2.2|

theorem GoodLeg.slope (h : L.GoodLeg J center j x) (hm : sense j)
    (hn : 0 < J.N) (hx : 0 < signed j J.Z+x) :
    ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 (center,x),
      ∃ d, HasDerivAt (L.leg J z.2.1 j) d z.2.2 ∧ 1/z.1 ≤ j*d ∧ j*d ≤ z.1 := by
  let r := j/J.N*((signed j J.Z+x)*Real.exp x*Real.exp (j*J.N))
  have hp : 0 < j*r := by
    rw [show j*r = ((signed j J.Z+x)*Real.exp x*Real.exp (j*J.N))/J.N by
      unfold r; rcases hm with rfl|rfl <;> ring]
    positivity
  have hh := half_pos hp
  have hc := partial_near (F := fun q => L.leg J q j) h.smooth h.base_d
    (sub_lt_self r hh) (lt_add_of_pos_right r hh)
  filter_upwards [((eventually_ge_atTop (2/(j*r))).and (eventually_ge_atTop (2*(j*r)))).prod_mk hc]
    with z hz
  obtain ⟨⟨hl,hu⟩,d,hd,he⟩ := hz
  have h₁ : 0 < z.1 := lt_of_lt_of_le (by positivity) hl
  have h₂ : 1/z.1 ≤ j*r/2 := by
    rw [div_le_iff₀ h₁]
    rw [div_le_iff₀ hp] at hl
    linarith only [hl]
  refine ⟨_,he,?_⟩
  rcases hm with h'|h' <;> rw [h'] at hd hp hu h₂ ⊢ <;>
    constructor <;> linarith only [hd.1,hd.2,hp,hu,h₂]

theorem GoodLeg.controlled (h : L.GoodLeg J center j x) (hm : sense j)
    (hn : 0 < J.N) (hx : 0 < signed j J.Z+x) :
    ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 (center,x), L.Controlled J j z.1 z.2 := by
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 (center,x)
  let v := fun p : Param × ℝ => ((p.1.1,p.1.2.1,(0:ℝ)),p.2)
  let w := fun p : Param × ℝ => ((p.1.1,(0:ℝ),(0:ℝ)),p.2)
  have hv : Tendsto v (𝓝 (center,x)) (𝓝 (center,x)) :=
    (show Continuous v by unfold v; fun_prop).tendsto _
  have hw : Tendsto w (𝓝 (center,x)) (𝓝 (center,x)) :=
    (show Continuous w by unfold w; fun_prop).tendsto _
  have ht : Tendsto (@Prod.snd ℝ (Param × ℝ)) l (𝓝 (center,x)) := tendsto_snd
  filter_upwards [h.slope hm hn hx,ht.eventually h.near,(hw.comp ht).eventually h.near,
    joint_lip h.smooth tendsto_fst ht (hv.comp ht),joint_lip h.smooth tendsto_fst ht (hw.comp ht)]
    with z hs hg hf hi hu
  obtain ⟨M,⟨c,e,d⟩,s⟩ := z
  have he : L.leg J (c,0,0) j s = baseLeg J j s := hf.model rfl
  refine ⟨hg,hs,?_,?_⟩
  · simpa [v,Prod.dist_eq] using hi
  rw [← show L.leg J (c,0,0) j s = baseLeg J j s from he]
  simpa [w,Prod.dist_eq,max_assoc] using hu

end DH5.Three.Law
end
