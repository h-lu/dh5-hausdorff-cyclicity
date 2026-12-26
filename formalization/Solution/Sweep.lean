module

public import Solution.ProfileCap

/-! ### A bounded rotation range with a terminal angle free of nonattractors -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

structure Sweep where
  X : QuadField
  m : Point
  σ : ℝ
  L : ℝ
  U : ℝ
  sign : sense σ
  zero : X.eval m = 0
  width : U-L < Real.pi
  start : ∀ C, ¬oriented (spin X σ L) m σ C
  stop : ∀ C, oriented (spin X σ U) m σ C → floquetMultiplier (spin X σ U) C < 1
  small : ∀ β ∈ Icc L U, ∀ C, oriented (spin X σ β) m σ C → SmallRadius (rad C m)
  bend : ∀ β ∈ Icc L U, ∀ C, oriented (spin X σ β) m σ C →
    floquetMultiplier (spin X σ β) C = 1 → Bent (spin X σ β) m C

namespace Sweep
abbrev Y (A : Sweep) := spin A.X A.σ
abbrev S (A : Sweep) (β : ℝ) := oriented (A.Y β) A.m A.σ
structure Mark (A : Sweep) (x β : ℝ) (C : Orbit) : Prop where
  angle : β ∈ Icc A.L A.U
  cycle : A.S β C
  at_x : span C A.m = x

def dom (A : Sweep) : Set ℝ := {x | ∃ β C, A.Mark x β C}

open Classical in
def g (A : Sweep) (x : ℝ) := if h : x ∈ A.dom then (show ∃ β C, A.Mark x β C from h).choose else A.L

open Classical in
def cy (A : Sweep) (x : ℝ) := if h : x ∈ A.dom then
  (show ∃ β C, A.Mark x β C from h).choose_spec.choose else ∅

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}

theorem mark (h : x ∈ A.dom) : A.Mark x (A.g x) (A.cy x) := by
  simp only [g,cy,dite_eq_left h]
  exact (show ∃ β C, A.Mark x β C from h).choose_spec.choose_spec

theorem narrow (h : α ∈ Icc A.L A.U) (k : β ∈ Icc A.L A.U) : |β-α| < Real.pi := by
  rw [abs_lt]; constructor <;> linarith only [h.1,h.2,k.1,k.2,A.width]

namespace Mark
variable (h : A.Mark x α C)
include h
theorem mem : x ∈ A.dom := ⟨α,C,h⟩
theorem pos : 0 < x := h.at_x ▸ h.cycle.1.span_pos
theorem lower : A.L < α := h.angle.1.lt_of_ne fun he => A.start C (he.symm ▸ h.cycle)
theorem upper : α ≤ A.U := h.angle.2
theorem small : SmallRadius (rad C A.m) := A.small _ h.angle _ h.cycle
theorem profile : Profile (A.Y α) A.m (rad C A.m) :=
  h.cycle.1.profile (rotated_zero A.zero _)
theorem full : Profile.Full (A.Y α) A.m A.σ (rad C A.m) :=
  h.cycle.full (rotated_zero A.zero _)
theorem bent : floquetMultiplier (A.Y α) C = 1 → Bent (A.Y α) A.m C :=
  A.bend _ h.angle _ h.cycle
theorem limitCycle : IsLimitCycle (A.Y α) C := by
  by_cases he : floquetMultiplier (A.Y α) C = 1
  · exact ((h.bent he).double h.cycle.1 he).1
  exact (simple_of_ne h.cycle.1.1 he).1
theorem interior (he : 1 ≤ floquetMultiplier (A.Y α) C) : α < A.U := by
  exact h.upper.lt_of_ne fun hh => by subst α; exact he.not_gt (A.stop _ h.cycle)
theorem eq (k : A.Mark x β D) : α = β ∧ C = D := by
  exact (oriented.unique A.sign A.zero (narrow h.angle k.angle) h.cycle k.cycle).resolve_right
    (fun hj => h.cycle.1.span_ne k.cycle.1 hj (h.at_x.trans k.at_x.symm))
theorem value : A.g x = α := ((mark h.mem).eq h).1
theorem image : A.cy x = C := ((mark h.mem).eq h).2
theorem nested (k : A.Mark y β D) (hxy : x < y) : ∀ p ∈ C, inside D p := by
  rcases oriented.compare A.sign A.zero (narrow h.angle k.angle) h.cycle k.cycle
    (by rw [h.at_x,k.at_x]; exact hxy.le) with ⟨_,rfl⟩|hi
  · exact (hxy.ne (h.at_x.symm.trans k.at_x)).elim
  exact hi
theorem ordered (k : A.Mark y β D) (hxy : x ≤ y) (v : Point) : rad D A.m v ≤ rad C A.m v :=
  oriented.order_rad A.sign A.zero (narrow h.angle k.angle) h.cycle k.cycle
    (by rw [h.at_x,k.at_x]; exact hxy) v
end Mark

theorem locate (h : β ∈ Icc A.L A.U) (hc : A.S β C) : A.Mark (span C A.m) β C := ⟨h,hc,rfl⟩
end Sweep

end DH5
end
