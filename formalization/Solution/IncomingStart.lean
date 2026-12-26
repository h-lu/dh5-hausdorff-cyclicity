module

public import Solution.UpperFlat

/-! ### The negative branch starts below arbitrary powers of the cubic -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Track Chart

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {d : ℕ → Shot}

theorem entry (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Upper.Passage (p i) (C i) (b i) (d i)) {N : ℕ} (hn : 0 < N) :
    ∀ᶠ i in atTop, (∀ s ≥ Upper.r (d i), 0 < G (p i) s) ∧
      (∀ s ≤ -1, G (p i) s < 0) ∧
      V (C i) (-1) < G (p i) (Upper.r (d i))^N ∧ V (C i) (-1) < (-G (p i) (-1))^N := by
  have h₁ := (Upper.height_limit h hb).mul_const ((128*(N:ℝ))^N)
  have h₂ := (Upper.height_limit h hb).mul_const ((16*(N:ℝ))^N)
  rw [zero_mul] at h₁ h₂
  filter_upwards [Upper.estimate h hb hd hn,h₁.eventually_lt_const one_pos,
    h₂.eventually_lt_const one_pos] with i hi hj hk
  refine ⟨hi.direction.1,hi.direction.2,?_,?_⟩
  · apply lt_of_le_of_lt (hi.start (h.orbit i))
    rw [mul_pow,← mul_assoc]
    exact mul_lt_of_lt_one_left (pow_pos (hi.direction.1 _ le_rfl) _) hj
  apply lt_of_le_of_lt (hi.last (h.orbit i))
  rw [mul_pow,← mul_assoc]
  exact mul_lt_of_lt_one_left (pow_pos (neg_pos.mpr (hi.direction.2 _ le_rfl)) _) hk

theorem barrier_start (h : Sequence p C 0) {N : ℕ} (hn : 0 < N) :
    ∀ᶠ i in atTop, G (p i) (-1) < 0 ∧ V (C i) (-1) < (-G (p i) (-1))^N := by
  obtain ⟨d,hd⟩ := Upper.passages h (b := fun _ => -1) tendsto_const_nhds
  exact (entry h tendsto_const_nhds hd hn).mono fun _ hi => ⟨hi.2.1 _ le_rfl,hi.2.2.2⟩

theorem barrier_from_right {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hb : f b < 0)
    (hd : ∀ t ∈ Ico a b, f t = 0 → ∃ d, HasDerivAt f d t ∧ 0 < d) : f a < 0 := by
  by_contra! ha
  have hn : (Icc a b ∩ f ⁻¹' {0}).Nonempty := by
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hab hc ⟨hb.le,ha⟩
    exact ⟨x,hx,he⟩
  have hk : IsCompact (Icc a b ∩ f ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t,ht,hm⟩ := hk.exists_isMaxOn hn continuousOn_id
  have he : f t = 0 := ht.2
  have ht' := ht.1.2.lt_of_ne (by rintro rfl; exact hb.ne he)
  obtain ⟨d,hf,hp⟩ := hd t ⟨ht.1.1,ht'⟩ he
  obtain ⟨z,hz,hi⟩ := ((after_pos hf hp).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht'))).exists
  have hsub : Icc z b ⊆ Icc a b := Icc_subset_Icc (ht.1.1.trans hi.1.le) le_rfl
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc' hi.2.le (hc.mono hsub) ⟨hb.le,he ▸ hz.le⟩
  exact (hi.1.trans_le hx.1).not_ge (hm (show x ∈ Icc a b ∩ f ⁻¹' {0} from ⟨hsub hx,hx'⟩))

end DH5.Infinity
end
