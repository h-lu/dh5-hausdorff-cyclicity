module

public import Solution.SweepCompact

/-! ### The radius domain has no gaps -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}

namespace Mark
variable (h : A.Mark x α C)
include h
theorem local_graph :
    ∀ᶠ a in 𝓝 x, (x < a ∨ α < A.U) →
      a ∈ A.dom ∧ Sides (floquetMultiplier (A.Y α) C) x α a (A.g a) := by
  obtain ⟨f,h₀,hf,he⟩ := oriented.graph A.sign A.zero h.cycle h.bent
  rw [h.at_x] at h₀ hf he
  have ht : Tendsto f (𝓝 x) (𝓝 α) := h₀ ▸ hf.tendsto
  have hh : ∀ᶠ a in 𝓝 x, α < A.U → f a ≤ A.U := by
    by_cases ha : α < A.U
    · exact (ht.eventually_lt_const ha).mono fun _ h _ => h.le
    exact Eventually.of_forall fun _ h => (ha h).elim
  filter_upwards [ht.eventually_const_lt h.lower,he,hh] with a ha he' hh' hu
  obtain ⟨hs,D,hd,hx⟩ := he'
  have hb : f a ≤ A.U := by
    rcases h.upper.eq_or_lt with rfl|hl
    · exact (hs.rightDown (hu.resolve_right (lt_irrefl _)) (A.stop _ h.cycle)).le
    exact hh' hl
  have k : A.Mark a (f a) D := ⟨⟨ha.le,hb⟩,hd,hx⟩
  exact ⟨k.mem,k.value.symm ▸ hs⟩

theorem right : ∀ᶠ a in 𝓝[>] x,
    a ∈ A.dom ∧ Sides (floquetMultiplier (A.Y α) C) x α a (A.g a) :=
  eventually_nhdsWithin_iff.mpr (h.local_graph.mono fun _ h ha => h (.inl ha))

theorem left (ha : α < A.U) : ∀ᶠ a in 𝓝[<] x,
    a ∈ A.dom ∧ Sides (floquetMultiplier (A.Y α) C) x α a (A.g a) :=
  (h.local_graph.mono fun _ h => h (.inr ha)).filter_mono nhdsWithin_le_nhds

theorem beyond : ∃ y ∈ A.dom, x < y := by
  obtain ⟨y,⟨hy,_⟩,hl⟩ := (h.right.and self_mem_nhdsWithin).exists
  exact ⟨y,hy,hl⟩
end Mark

theorem connected (A : Sweep) : A.dom.OrdConnected := by
  rw [ordConnected_def]
  intro x hx y hy z hz
  obtain ⟨t,⟨⟨ht,_⟩,htz⟩,he⟩ := ((compact hy).inter_right (isClosed_Iic (a := z))).exists_isMaxOn
    ⟨x,⟨hx,hz.1.trans hz.2⟩,hz.1⟩ continuousOn_id
  rcases (show t ≤ z from htz).eq_or_lt with rfl|hl
  · exact ht
  obtain ⟨a,⟨ha,_⟩,hh⟩ := ((mark ht).right.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hl))).exists
  exact (hh.1.not_ge (he (show a ∈ _ ∩ Iic z from ⟨⟨ha,hh.2.le.trans hz.2⟩,hh.2.le⟩))).elim

theorem continuous_g (A : Sweep) : ContinuousOn A.g A.dom := by
  intro x hx
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  obtain ⟨y,hy,hxy⟩ := (mark hx).beyond
  have h : ∀ᶠ i in l, i ∈ A.dom := hl self_mem_nhdsWithin
  obtain ⟨z,_,_,ht,hg,_⟩ := limit_mark (s := id) h (mark hy)
    (hl (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hxy)))
  have he : z = x := tendsto_nhds_unique ht (tendsto_id'.mpr (hl.trans nhdsWithin_le_nhds))
  exact he ▸ hg

theorem segment (hx : x ∈ A.dom) (hy : y ∈ A.dom) : ContinuousOn A.g (Icc x y) :=
  A.continuous_g.mono (A.connected.out hx hy)

theorem first (hx : x ∈ A.dom) : ∃ a ∈ A.dom, a ≤ x ∧ A.g a = A.U := by
  obtain ⟨a,⟨ha,hl⟩,he⟩ := (compact hx).exists_isMinOn ⟨x,hx,le_rfl⟩ continuousOn_id
  refine ⟨a,ha,hl,(mark ha).upper.eq_or_lt.resolve_right fun hh => ?_⟩
  obtain ⟨s,⟨hs,_⟩,hsa⟩ := (((mark ha).left hh).and self_mem_nhdsWithin).exists
  exact (show s < a from hsa).not_ge (he (show s ∈ A.dom ∩ Iic x from
    ⟨hs,(show s < a from hsa).le.trans hl⟩))

end DH5.Sweep
end
