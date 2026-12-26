module

public import Solution.NeutralBend

/-! ### Exact level sets and the radial description of the enclosed disk -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {C : Orbit} {m p v : Point}

namespace marked
variable (h : marked X m C)
include h

theorem level (hp : p ∈ C) : rad C m (p-m) = 1 :=
  rad_unique h one_pos (by simpa using hp)

theorem level_iff : rad C m (p-m) = 1 ↔ p ∈ C := by
  refine ⟨fun hr => ?_,h.level⟩
  have hn : p-m ≠ 0 := by intro hz; simp [hz] at hr
  have ha := (rad_hit h.2 hn).2
  simpa [hr] using ha

theorem disk_le (hp : p ∈ disk C) : rad C m (p-m) ≤ 1 := by
  by_cases he : p-m = 0
  · simp [he]
  obtain ⟨hr,hy⟩ := rad_hit h.2 he
  obtain ⟨n,hn⟩ := support_exists h hy
  exact hn.ray_level hr ▸ hn.below p hp

theorem sublevel : rad C m (p-m) < 1 ↔ inside C p := by
  constructor
  · intro hp
    by_cases he : m = p
    · subst p; exact h.2
    let r := rad C m (p-m)
    have hr : 0 < r := (rad_hit h.2 (sub_ne_zero.mpr (Ne.symm he))).1
    let y := m + r⁻¹ • (p-m)
    have hy : y ∈ C := (rad_hit h.2 (sub_ne_zero.mpr (Ne.symm he))).2
    have hn : m ≠ y := fun h' => h.2.1 (h' ▸ hy)
    obtain ⟨_,hs,_,hi,_⟩ := periodic_disk X C h.1
    have hi' : p ∈ interior (disk C) := by
      have h₀ : (1-r) • m+r • y = p := by
        dsimp only [y]
        rw [smul_add,smul_inv_smul₀ hr.ne',sub_smul,one_smul]
        abel
      exact h₀ ▸ hs (show m ∈ disk C from Or.inr h.2) (show y ∈ disk C from Or.inl hy) hn
        (show 0 < 1-r from sub_pos.mpr hp) hr (by ring)
    rwa [hi] at hi'
  intro hi
  exact (h.disk_le (Or.inr hi)).lt_of_ne fun he => hi.1 (h.level_iff.mp he)

theorem closed_level : rad C m (p-m) ≤ 1 ↔ p ∈ disk C := by
  refine ⟨fun hp => ?_,h.disk_le⟩
  rcases hp.eq_or_lt with hh|hh
  · exact Or.inl (h.level_iff.mp hh)
  exact Or.inr (h.sublevel.mp hh)

theorem section_level (hp : p ∈ C) {s : ℝ} (hs : -1 < s) :
    rad C m (sectionPoint m p s-m) = 1+s := by
  rw [show sectionPoint m p s-m = (1+s) • (p-m) by
    rw [sectionPoint,add_smul,one_smul]; abel,rad_smul h (by linarith : 0 < 1+s),h.level hp,mul_one]

theorem section_side (hp : p ∈ C) {s : ℝ} (hs : -1 < s) :
    (s < 0 → inside C (sectionPoint m p s)) ∧
    (0 < s → sectionPoint m p s ∉ disk C) := by
  rw [← h.sublevel,← h.closed_level,h.section_level hp hs]
  constructor <;> intro <;> linarith
end marked

end DH5
end
