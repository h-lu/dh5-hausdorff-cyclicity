module

public import Solution.SweepOrder

/-! ### The two arms and the unique neutral minimum -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}

namespace Mark
variable (h : A.Mark x α C)
include h
theorem left_rise (he : floquetMultiplier (A.Y α) C ≤ 1) (k : A.Mark y β D)
    (hy : y < x) : α < β :=
  lt_of_not_ge fun ha => he.not_gt (k.unstable h hy ha)

theorem right_rise (he : 1 ≤ floquetMultiplier (A.Y α) C) (k : A.Mark y β D)
    (hy : x < y) : α < β :=
  lt_of_not_ge fun ha => he.not_gt (h.stable k hy ha)

theorem minimum (he : floquetMultiplier (A.Y α) C = 1) (k : A.Mark y β D) :
    α < β ∨ x = y ∧ α = β ∧ C = D := by
  rcases lt_trichotomy x y with hy|rfl|hy
  · exact Or.inl (h.right_rise he.ge k hy)
  · exact Or.inr ⟨rfl,h.eq k⟩
  exact Or.inl (h.left_rise he.le k hy)

theorem hyperbolic (he : floquetMultiplier (A.Y α) C ≠ 1) : simple (A.Y α) C :=
  simple_of_ne h.cycle.1.1 he

theorem attracting (he : floquetMultiplier (A.Y α) C < 1) : IsAttracting (A.Y α) C :=
  ⟨floquetMultiplier_pos h.cycle.1.1,he⟩

theorem pair_of (k : A.Mark y α D) (hy : x < y) : pair (A.Y α) (A.S α) C D := by
  have hs := h.stable k hy le_rfl
  have hu := h.unstable k hy le_rfl
  have hi := h.nested k hy
  refine ⟨fun he => hy.ne (h.at_x.symm.trans (he.symm ▸ k.at_x)),?_,hi,
    h.hyperbolic hs.ne,h.attracting hs,k.hyperbolic hu.ne',hu⟩
  intro E
  refine ⟨fun ha => ?_,by rintro (rfl|rfl); exact h.cycle; exact k.cycle⟩
  have he := locate h.angle ha
  have hw : x ≤ span E A.m := le_of_not_gt fun hl =>
    hs.not_ge (he.unstable h hl le_rfl).le
  have hw' : span E A.m ≤ y := le_of_not_gt fun hl =>
    hu.not_ge (k.stable he hl le_rfl).le
  rcases hw.eq_or_lt with heq|h₁
  · exact Or.inl (he.eq (heq ▸ h)).2
  rcases hw'.eq_or_lt with heq|h₂
  · exact Or.inr (he.eq (heq.symm ▸ k)).2
  exact ((he.stable k h₂ le_rfl).not_ge (h.unstable he h₁ le_rfl).le).elim

theorem companion (he : 1 < floquetMultiplier (A.Y α) C) :
    ∃ y D, A.Mark y α D ∧ y < x := by
  obtain ⟨t,⟨ht,hs⟩,hl⟩ := ((h.left (h.interior he.le)).and
    (show ∀ᶠ t in 𝓝[<] x, t < x from self_mem_nhdsWithin)).exists
  have hn := hs.leftDown hl he
  obtain ⟨a,ha,hat,hg⟩ := first ht
  obtain ⟨y,hy,hh⟩ := intermediate_value_Icc' hat (segment ha ht)
    (show α ∈ Icc _ _ from ⟨hn.le,hg.symm ▸ h.upper⟩)
  have hk := mark (A.connected.out ha ht hy)
  rw [hh] at hk
  exact ⟨y,_,hk,hy.2.trans_lt hl⟩

theorem neutral (he : floquetMultiplier (A.Y α) C = 1) :
    sole (A.S α) C ∧ doubleCycle (A.Y α) C ∧ oneSided (A.Y α) A.m C ∧
      foldAt A.Y A.m α C := by
  have hb := h.bent he
  refine ⟨fun D => ⟨fun hd => ?_,fun he => he.symm ▸ h.cycle⟩,
    hb.double h.cycle.1 he,hb.side h.cycle.1 he,oriented.fold A.sign h.cycle hb he⟩
  exact ((h.minimum he (locate h.angle hd)).resolve_left (lt_irrefl _)).2.2.symm

theorem lower_partner {t : ℝ}
    (hl : α < t) (hh : t ≤ A.U) : ∃ y D, A.Mark y t D ∧ y < x ∧ IsAttracting (A.Y t) D := by
  obtain ⟨a,ha,hax,hg⟩ := first h.mem
  obtain ⟨y,hy,hh'⟩ := intermediate_value_Icc' hax (segment ha h.mem)
    (show t ∈ Icc _ _ from ⟨h.value.symm ▸ hl.le,hg.symm ▸ hh⟩)
  have hk := mark (A.connected.out ha h.mem hy)
  rw [hh'] at hk
  have hyx := hy.2.lt_of_ne fun hy' => hl.ne (h.value.symm.trans (hy' ▸ hh'))
  exact ⟨y,_,hk,hyx,hk.attracting (hk.stable h hyx hl.le)⟩
end Mark

end DH5.Sweep
end
