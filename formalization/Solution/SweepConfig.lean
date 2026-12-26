module

public import Solution.SweepPair

/-! ### Exhaustion of all images and existence of a fold below a repeller -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}

theorem Mark.other (h : A.Mark x α C) (k : A.Mark y α D) (he : C ≠ D) :
    pair (A.Y α) (A.S α) C D ∨ pair (A.Y α) (A.S α) D C := by
  rcases lt_trichotomy x y with ht|rfl|ht
  · exact Or.inl (h.pair_of k ht)
  · exact (he (h.eq k).2).elim
  exact Or.inr (k.pair_of h ht)

theorem Mark.equal_stable (h : A.Mark x α C) (k : A.Mark y α D)
    (hh : IsAttracting (A.Y α) C) (hk : IsAttracting (A.Y α) D) : C = D := by
  by_contra hn
  rcases h.other k hn with h'|h'
  · exact hk.2.not_ge (le_of_lt h'.2.2.2.2.2.2)
  exact hh.2.not_ge (le_of_lt h'.2.2.2.2.2.2)

theorem Mark.equal_unstable (h : A.Mark x α C) (k : A.Mark y α D)
    (hh : IsRepelling (A.Y α) C) (hk : IsRepelling (A.Y α) D) : C = D := by
  by_contra hn
  rcases h.other k hn with h'|h'
  · exact h'.2.2.2.2.1.2.not_ge (le_of_lt hh)
  exact h'.2.2.2.2.1.2.not_ge (le_of_lt hk)

theorem classes (ha : α ∈ Icc A.L A.U) :
    ((∀ C, ¬ A.S α C) ∨ ∃ C, single (A.Y α) (A.S α) C) ∨
      (∃ C, sole (A.S α) C ∧ doubleCycle (A.Y α) C ∧ oneSided (A.Y α) A.m C) ∨
      ∃ C D, pair (A.Y α) (A.S α) C D := by
  by_cases h : ∃ C, A.S α C
  · obtain ⟨C,hc⟩ := h
    have k := locate ha hc
    by_cases hn : ∃ D, A.S α D ∧ D ≠ C
    · obtain ⟨D,hd,he⟩ := hn
      exact Or.inr (Or.inr ((k.other (locate ha hd) he.symm).elim
        (fun h => ⟨_,_,h⟩) fun h => ⟨_,_,h⟩))
    have hs : sole (A.S α) C := fun D => ⟨fun hd => Classical.byContradiction fun he => hn ⟨_,hd,he⟩,
      fun he => he.symm ▸ hc⟩
    rcases lt_trichotomy (floquetMultiplier (A.Y α) C) 1 with hl|hl|hl
    · exact Or.inl (Or.inr ⟨C,hs,k.hyperbolic hl.ne,k.attracting hl⟩)
    · obtain ⟨_,h₁,h₂,_⟩ := k.neutral hl
      exact Or.inr (Or.inl ⟨C,hs,h₁,h₂⟩)
    obtain ⟨_,_,hD,hh⟩ := k.companion hl
    exact (hn ⟨_,hD.cycle,(hD.pair_of k hh).1⟩).elim
  exact Or.inl (Or.inl (not_exists.mp h))

theorem Mark.bottom (h : A.Mark x α C) (he : 1 ≤ floquetMultiplier (A.Y α) C) :
    ∃ y β D, A.Mark y β D ∧ floquetMultiplier (A.Y β) D = 1 ∧ β ≤ α := by
  rcases he.eq_or_lt with hh|hh
  · exact ⟨x,α,C,h,hh.symm,le_rfl⟩
  obtain ⟨y,⟨hy,hyx⟩,hm⟩ := (compact h.mem).exists_isMinOn ⟨x,h.mem,le_rfl⟩
    (A.continuous_g.mono inter_subset_left)
  have hu : A.g y ≤ α := (hm (show x ∈ A.dom ∩ Iic x from ⟨h.mem,le_rfl⟩)).trans_eq h.value
  have k := mark hy
  refine ⟨_,_,_,k,?_,hu⟩
  rcases lt_trichotomy (floquetMultiplier (A.Y (A.g y)) (A.cy y)) 1 with hl|hl|hl
  · have hlt : y < x := (show y ≤ x from hyx).lt_of_ne fun he' => by
      subst y; rw [h.value,h.image] at hl; exact hl.not_ge he
    obtain ⟨a,⟨ha,hg⟩,hh⟩ := (k.right.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hlt))).exists
    exact ((hg.rightDown hh.1 hl).not_ge (hm (show a ∈ A.dom ∩ Iic x from ⟨ha,hh.2.le⟩))).elim
  · exact hl
  obtain ⟨a,⟨ha,hg⟩,hh⟩ := ((k.left (k.interior hl.le)).and
    (show ∀ᶠ a in 𝓝[<] y, a < y from self_mem_nhdsWithin)).exists
  exact ((hg.leftDown hh hl).not_ge (hm (show a ∈ A.dom ∩ Iic x from ⟨ha,hh.le.trans hyx⟩))).elim

end DH5.Sweep
end
