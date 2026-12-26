module

public import FourCycles.Orbits
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# From one nest to the plane (§16)

No finiteness of the set of periodic orbits or of the set of cycles is assumed.
-/

namespace FourCycles

open Set

variable {F : Field}

theorem DiskMarks.subset_good (h : DiskMarks F) : F.marks ⊆ F.good := by
  rintro b ⟨Γ, hc, hb, hs⟩
  obtain ⟨a, ha, _, hu⟩ := h Γ hc
  rwa [hu b hb hs]

theorem DiskMarks.cover (h : DiskMarks F) {Γ : Orbit} (hc : Γ ∈ F.cycles) :
    ∃ a ∈ F.marks, Γ ∈ F.nest a := by
  obtain ⟨a, ha, hs, _⟩ := h Γ hc
  have hn : Γ ∈ F.nest a := ⟨hc, ha.1, hs⟩
  exact ⟨a, ⟨Γ, hn⟩, hn⟩

theorem DiskMarks.disjoint (h : DiskMarks F) {a b : Plane} (hab : a ≠ b) :
    Disjoint (F.nest a) (F.nest b) := by
  apply Set.disjoint_left.mpr
  rintro Γ ⟨hc, ha, hsa⟩ ⟨_, hb, hsb⟩
  obtain ⟨z, _, _, hu⟩ := h Γ hc
  exact hab ((hu a ha hsa).trans (hu b hb hsb).symm)

theorem DiskMarks.one (h : DiskMarks F) (hm : F.marks.encard ≤ 1) :
    ∃ a, F.cycles = F.nest a := by
  obtain ⟨a, ha⟩ : ∃ a, F.marks ⊆ {a} := by
    rcases Set.encard_le_one_iff_eq.mp hm with he | ⟨a, he⟩
    · exact ⟨0, by simp [he]⟩
    · exact ⟨a, he.subset⟩
  refine ⟨a, Subset.antisymm ?_ (fun _ hΓ => hΓ.1)⟩
  intro Γ hc
  obtain ⟨b, hb, hn⟩ := h.cover hc
  rwa [Set.mem_singleton_iff.mp (ha hb)] at hn

theorem DiskMarks.pair (h : DiskMarks F) {a b : Plane} (hm : F.marks = {a, b}) :
    F.cycles = F.nest a ∪ F.nest b := by
  ext Γ
  constructor
  · intro hc
    obtain ⟨z, hz, hn⟩ := h.cover hc
    rw [hm, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Or.inl hn
    · exact Or.inr hn
  · rintro (hn | hn) <;> exact hn.1

/-- Orient the pair with a singleton second. -/
theorem nest_alternatives (hd : DiskMarks F) (hg : F.good.encard ≤ 2)
    (hu : Distribution F) :
    (∃ a, F.cycles = F.nest a) ∨
      ∃ a b, a ≠ b ∧ F.marks = {a, b} ∧ (F.nest b).encard = 1 := by
  by_cases hs : F.marks.encard ≤ 1
  · exact Or.inl (hd.one hs)
  right
  have hm := (Set.encard_mono hd.subset_good).trans hg
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp (lt_of_not_ge hs)
  have hsub : ({a, b} : Set Plane) ⊆ F.marks := Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  have hpair : F.marks = {a, b} := by
    apply Eq.symm
    apply (Set.toFinite {a, b}).eq_of_subset_of_encard_le hsub
    rwa [Set.encard_pair hab]
  rcases hu.singleton a ha b hb hab with ha' | hb'
  · exact ⟨b, a, Ne.symm hab, hpair.trans (Set.pair_comm _ _), ha'⟩
  · exact ⟨a, b, hab, hpair, hb'⟩

/-- Plane bound, equality case, and Corollary 1.2 from the per-nest bound. -/
theorem plane_count (hd : DiskMarks F) (hg : F.good.encard ≤ 2)
    (hu : Distribution F) (hn : NestBound F) :
    F.cycles.encard ≤ 4 ∧ (F.cycles.encard = 4 → ThreeOne F) ∧
      (¬ F.positiveDefinite → F.cycles.encard ≤ 3) := by
  rcases nest_alternatives hd hg hu with ⟨a, ha⟩ | ⟨a, b, hab, hm, hb⟩
  · have hc : F.cycles.encard ≤ 3 := by rw [ha]; exact hn a
    have hlt : F.cycles.encard < 4 := hc.trans_lt (by norm_num)
    exact ⟨hlt.le, fun he => (hlt.ne he).elim, fun _ => hc⟩
  have hun := hd.pair hm
  have hdj := hd.disjoint hab
  have hc : F.cycles.encard = (F.nest a).encard + 1 := by
    rw [hun, Set.encard_union_eq hdj, hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]
    exact (add_le_add_left (hn a) 1).trans (by norm_num)
  · intro he
    refine ⟨a, b, hab, hm, hdj, hun, ?_, hb⟩
    have he' : (F.nest a).encard + 1 = (3 : ℕ∞) + 1 := by
      rw [← hc, he]; norm_num
    exact (ENat.add_left_injective_of_ne_top (by simp : (1 : ℕ∞) ≠ ⊤)) he'
  · intro hH
    have hsa := hu.both hH a (by simp [hm]) b (by simp [hm]) hab
    rw [hc, hsa]
    norm_num

theorem ThreeOne.encard (h : ThreeOne F) : F.cycles.encard = 4 := by
  obtain ⟨a, b, _, _, hd, hu, ha, hb⟩ := h
  rw [hu, Set.encard_union_eq hd, ha, hb]
  norm_num

/-- Hilbert's number in §1, distinct from the binary form `Field.H`. -/
noncomputable def H2 : ℕ∞ := ⨆ F : Field, F.cycles.encard

theorem hilbert_number (upper : ProposedBound) (lower : Attainment) : H2 = 4 := by
  obtain ⟨F, hF⟩ := lower
  exact le_antisymm (iSup_le fun G => (upper G).2.1)
    (hF.trans (le_iSup (fun G : Field => G.cycles.encard) F))

end FourCycles
