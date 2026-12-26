module

public import Solution.CycleOrder

/-! ### The two signs of the displacement including the neutral case -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem strict_bottom {f : ℝ → ℝ} (hc : C2 f 0) (hz : deriv f 0 = 0)
    (hs : 0 < iteratedDeriv 2 f 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → f 0 < f s := by
  rw [two_eq] at hs
  obtain ⟨a,ha,hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (before_pos hc.dd hs)
  obtain ⟨b,hb,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (after_pos hc.dd hs)
  obtain ⟨c,d,hc',hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.eventually (by simp))
  filter_upwards [Ioo_mem_nhds (show a < 0 from ha) (show 0 < b from hb),
    Ioo_mem_nhds hc'.1 hc'.2] with s hs hd hne
  have hh (t) (ht : t ∈ Ioo c d) : ContinuousAt f t ∧ DifferentiableAt ℝ f t :=
    ⟨(show C2 f t from hcd ht).continuousAt,(show C2 f t from hcd ht).differentiableAt (by norm_num)⟩
  rcases hne.lt_or_gt with h|h
  · have hi := Icc_subset_Ioo hd.1 hc'.2
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f h
      (fun _ ht => (hh _ (hi ht)).1.continuousWithinAt)
      (fun _ ht => (hh _ (hi (Ioo_subset_Icc_self ht))).2.differentiableWithinAt)
    have hp : deriv f t < deriv f 0 := hl ⟨hs.1.trans ht.1,ht.2⟩
    rwa [he,hz,div_lt_iff₀ (sub_pos.mpr h),zero_mul,sub_neg] at hp
  have hi := Icc_subset_Ioo hc'.1 hd.2
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f h
    (fun _ ht => (hh _ (hi ht)).1.continuousWithinAt)
    (fun _ ht => (hh _ (hi (Ioo_subset_Icc_self ht))).2.differentiableWithinAt)
  have hp : deriv f 0 < deriv f t := hr ⟨ht.1,ht.2.trans hs.2⟩
  rwa [he,hz,lt_div_iff₀ (sub_pos.mpr h),zero_mul,sub_pos] at hp

variable {X : QuadField} {C : Orbit} {m p : Point} {f : ℝ → ℝ}

theorem Bent.outwards (hb : Bent X m C) (hf : Return X C p (p-m) f) (he : floquetMultiplier X C = 1) :
    ∀ᶠ s in 𝓝 (0:ℝ), s ≠ 0 → s < f s := by
  have hc : C2 (disp f) 0 := hf.smooth.sub contDiffAt_id
  filter_upwards [strict_bottom hc (hf.deriv_zero he) (hb.pos hf)] with s hs hn
  simpa [disp,hf.fixed] using hs hn

theorem Bent.side (hb : Bent X m C) (hc : marked X m C) (he : floquetMultiplier X C = 1) :
    oneSided X m C := by
  intro p hp
  obtain ⟨T,f,τ,r,hh,_⟩ := hb p hp
  have hf : Return X C p (p-m) f := ⟨T,τ,r,hh⟩
  have hu := hb.outwards hf he
  have ha := before_pos hf.smooth.d (show 0 < deriv f 0 by rw [hf.first,he]; norm_num)
  have hv := lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)
  refine ⟨T,f,τ,r,hh,?_,?_⟩
  · filter_upwards [ha,hu.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds hv,
      self_mem_nhdsWithin] with s hs hh ht hx
    exact ⟨(hc.section_side hp ht).1 hx,hh (ne_of_lt hx),hs.trans_eq hf.fixed⟩
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds hv,
    self_mem_nhdsWithin] with s hh ht hx
  exact ⟨(hc.section_side hp ht).2 hx,hh (ne_of_gt hx)⟩

theorem oriented.fold {σ : ℝ} (hs : sense σ) {β : ℝ} (ho : oriented (spin X σ β) m σ C)
    (hb : Bent (spin X σ β) m C) (he : floquetMultiplier (spin X σ β) C = 1) :
    foldAt (spin X σ) m β C := by
  intro p hp
  obtain ⟨P,τ,r,T,h⟩ := oriented.section hs ho hp
  have hr : Return (spin X σ β) C p (p-m) (P β) := ⟨T,τ β,r,h.ret⟩
  exact ⟨T,r,P,τ,h.ret,h.map,h.time,h.hit,hr.deriv_zero he,hb.pos hr,h.dec⟩

end DH5
end
