module

public import Solution.ShotWings

/-! ### From zeros of the shooting difference to distinct marked periodic images -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {J : Cuts} {q : Param} {ε β z r s : ℝ}

theorem Good.top (h : L.Good J q z) (hm : Models q ε β) :
    ∃ p, Above p ∧ Moves (L.X ε β q.1) (L.topPoint ε (-1) z) p ∧
      Moves (L.X ε β q.1) p (L.topPoint ε 1 (L.across q z)) := by
  obtain ⟨u,hu⟩ := h.roof
  obtain ⟨hz,hh⟩ := (System.path_iff (by norm_num : (-1:ℝ) ≤ 1)).mp hu
  rw [across,hu.exit,← hz]
  refine ⟨_,?_,roof_move (u := u) hm h.h (show (-1:ℝ) < 0 by norm_num)
    (fun t ht => hh t ⟨ht.1,ht.2.trans zero_le_one⟩),
    roof_move (u := u) hm h.h zero_lt_one
    (fun t ht => hh t ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩)⟩
  simp [Above,topPoint,point,height]
  have := h.h
  positivity

theorem Good.low (h : L.Good J q z) (hm : Models q ε β) :
    ∃ p, Below p ∧ Moves (L.X ε β q.1) (lowPoint ε (-(1/J.N)) (L.enter J q z)) p ∧
      Moves (L.X ε β q.1) p (lowPoint ε (1/J.N) (L.below J q (L.enter J q z))) := by
  have hp := one_div_pos.mpr h.N
  have hn := neg_neg_of_pos hp
  obtain ⟨u,hu⟩ := h.bottom
  obtain ⟨hz,hh⟩ := (System.path_iff (hn.trans hp).le).mp hu
  rw [below,hu.exit,← hz]
  refine ⟨_,?_,low_move (L := L) (u := u) hm hn
    (fun t ht => hh t ⟨ht.1,ht.2.trans hp.le⟩),
    low_move (u := u) hm hp (fun t ht => hh t ⟨hn.le.trans ht.1,ht.2⟩)⟩
  have hu' : 0 < u 0 := (hh 0 ⟨hn.le,hp.le⟩).1.1
  simp [Below,lowPoint,point]
  exact div_neg_of_neg_of_pos (by norm_num) hu'

theorem Good.close (h : L.Good J q z) (hm : Models q ε β) (he : L.gap J q z = 0) :
    ∃ C, marked (L.X ε β q.1) m₀ C ∧ L.topPoint ε (-1) z ∈ C := by
  obtain ⟨p,hp,h₁,h₂⟩ := h.top hm
  obtain ⟨r,hr,h₃,h₄⟩ := h.low hm
  rw [sub_eq_zero.mp he] at h₄
  exact h₁.close ((h₂.trans (h.left.on_left hm h.N)).trans h₃)
    (h₄.trans (h.right.on_right hm h.N)) hp hr

theorem Good.radius {C : Orbit} (h : marked (L.X ε β q.1) m₀ C)
    (hp : L.topPoint ε (-1) z ∈ C) :
    rad C m₀ (1/ε,L.ray 1) = Real.exp z := by
  apply rad_unique h (Real.exp_pos z)
  rw [top_start] at hp
  convert! hp using 2
  ext <;> simp [sidePoint,point,m₀,signed,div_eq_mul_inv]; ring

theorem two (hm : Models q ε β) (hr : L.Good J q r) (hs : L.Good J q s)
    (he : L.gap J q r = 0) (hf : L.gap J q s = 0) (hn : r ≠ s) :
    Two (L.X ε β q.1) := by
  obtain ⟨C,hc,hp⟩ := hr.close hm he
  obtain ⟨D,hd,ht⟩ := hs.close hm hf
  refine ⟨C,D,?_,hc,hd⟩
  rintro rfl
  exact hn (Real.exp_injective ((Good.radius hc hp).symm.trans (Good.radius hd ht)))

end DH5.Three.Law
end
