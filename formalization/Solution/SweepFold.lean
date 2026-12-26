module

public import Solution.SharpCount

/-! ### The fold and its two arms in radius space -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}
variable {f : ℝ} {F : Orbit}

structure Fold (A : Sweep) (x f : ℝ) (F : Orbit) : Prop extends A.Mark x f F where
  eq_one : floquetMultiplier (A.Y f) F = 1

namespace Fold
variable (h : A.Fold x f F)
include h

theorem sides (k : A.Mark y β C) :
    (y < x ∧ f < β ∧ IsAttracting (A.Y β) C) ∨
    (y = x ∧ β = f ∧ C = F) ∨ (x < y ∧ f < β ∧ IsRepelling (A.Y β) C) := by
  rcases lt_trichotomy y x with hh|rfl|hh
  · have he := h.left_rise h.eq_one.le k hh
    exact Or.inl ⟨hh,he,k.attracting (k.stable h.toMark hh he.le)⟩
  · exact Or.inr (Or.inl ⟨rfl,k.eq h.toMark⟩)
  have he := h.right_rise h.eq_one.ge k hh
  exact Or.inr (Or.inr ⟨hh,he,h.unstable k hh he.le⟩)

theorem none (ha : α ∈ Ico A.L f) (C : Orbit) : ¬ A.S α C := by
  intro hc
  have k := locate (A := A) ⟨ha.1,ha.2.le.trans h.upper⟩ hc
  rcases h.minimum h.eq_one k with hh|hh
  · exact ha.2.not_ge hh.le
  exact ha.2.ne hh.2.1.symm

theorem rising (k : A.Mark y α C) (hxy : x ≤ y) (l : A.Mark z β D) (hyz : y < z) :
    α < β := by
  rcases hxy.eq_or_lt with rfl|hh
  · rw [(k.eq h.toMark).1]
    exact h.right_rise h.eq_one.ge l hyz
  exact k.right_rise (h.unstable k hh (h.right_rise h.eq_one.ge k hh).le).le l hyz

theorem falling (k : A.Mark y α C) (hyx : y ≤ x) (l : A.Mark z β D) (hzy : z < y) :
    α < β := by
  rcases hyx.eq_or_lt with rfl|hh
  · rw [(k.eq h.toMark).1]
    exact h.left_rise h.eq_one.le l hzy
  exact k.left_rise (k.stable h.toMark hh (h.left_rise h.eq_one.le k hh).le).le l hzy

theorem up_angle (k : A.Mark y α C) (hxy : x ≤ y) :
    1 ≤ floquetMultiplier (A.Y α) C := by
  rcases hxy.eq_or_lt with rfl|hh
  · obtain ⟨rfl,rfl⟩ := k.eq h.toMark
    exact h.eq_one.ge
  exact (h.unstable k hh (h.rising h.toMark le_rfl k hh).le).le

theorem down_angle (k : A.Mark y α C) (hyx : y < x) : IsAttracting (A.Y α) C :=
  k.attracting (k.stable h.toMark hyx (h.falling h.toMark le_rfl k hyx).le)

theorem mk_left (ha : α ∈ Ioc f A.U) :
    ∃ C, A.S α C ∧ span C A.m < x := by
  obtain ⟨y,C,k,hy,_⟩ := h.lower_partner ha.1 ha.2
  exact ⟨C,k.cycle,k.at_x.trans_lt hy⟩

end Fold

def rise (A : Sweep) (x : ℝ) := A.g '' (A.dom ∩ Ioi x)
def lastAngle (A : Sweep) (x : ℝ) := sSup (A.rise x)

theorem rise_bdd (A : Sweep) (x : ℝ) : BddAbove (A.rise x) := by
  refine ⟨A.U,?_⟩
  rintro _ ⟨s,⟨hs,_⟩,rfl⟩
  exact (mark hs).upper

namespace Fold
variable (h : A.Fold x f F)
include h

omit h in
theorem rise_mem (k : A.Mark y β C) (hy : x < y) : β ∈ A.rise x :=
  ⟨y,⟨k.mem,hy⟩,k.value⟩

theorem later (k : A.Mark y β C) (hy : x ≤ y) : β < A.lastAngle x := by
  obtain ⟨z,hz,hyz⟩ := k.beyond
  have hu := h.rising k hy (mark hz) hyz
  exact hu.trans_le (le_csSup (A.rise_bdd x) (rise_mem (mark hz) (hy.trans_lt hyz)))

theorem width_pos : f < A.lastAngle x := h.later h.toMark le_rfl

theorem end_le : A.lastAngle x ≤ A.U := by
  obtain ⟨z,hz,hxz⟩ := h.beyond
  exact csSup_le ⟨_,rise_mem (mark hz) hxz⟩ (by
    rintro _ ⟨s,⟨hs,_⟩,rfl⟩
    exact (mark hs).upper)

theorem mk_right (ha : α ∈ Ioo f (A.lastAngle x)) :
    ∃ C, A.S α C ∧ x < span C A.m := by
  obtain ⟨z,hz,hxz⟩ := h.beyond
  obtain ⟨_,⟨t,⟨ht,hxt⟩,rfl⟩,hg⟩ := exists_lt_of_lt_csSup
    (s := A.rise x) ⟨_,rise_mem (mark hz) hxz⟩ ha.2
  have hl : x < t := hxt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hl.le (segment h.mem ht)
    (show α ∈ Icc _ _ from ⟨h.value.trans_le ha.1.le,hg.le⟩)
  have k := mark (A.connected.out h.mem ht hy)
  rw [he] at k
  have hx := hy.1.lt_of_ne fun hh => ha.1.ne (h.value.symm.trans (hh.symm ▸ he))
  exact ⟨_,k.cycle,hx.trans_eq k.at_x.symm⟩

theorem nonattr (ha : α ∈ Ioo f (A.lastAngle x)) : nonattracting (A.Y α) A.m := by
  obtain ⟨C,hc,hx⟩ := h.mk_right ha
  have k := locate (A := A) ⟨h.lower.le.trans ha.1.le,ha.2.le.trans h.end_le⟩ hc
  exact ⟨C,k.limitCycle,hc.1.2,h.up_angle k hx.le⟩
end Fold

end DH5.Sweep
end
