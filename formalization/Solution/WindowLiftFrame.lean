module

public import Solution.WindowLift

/-! ### Exact transfer of the two homogeneous equations to a common sequence field -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {X : ℕ → QuadField} {m : ℕ → Point} {C : ℕ → Orbit} {p : ℕ → Params}
    {B : ℕ → Basis2} {β : ℕ → ℝ} {q : ℝ}

abbrev sx (z : ℕ → Point) := seq fun i => (z i).1
abbrev sy (z : ℕ → Point) := seq fun i => (z i).2

theorem axis_eq (B : ℕ → Basis2) (z : ℕ → Point) :
    (axes B).r (sx z) (sy z) = sx (fun i => (B i).symm (z i)) ∧
    (axes B).t (sx z) (sy z) = sy (fun i => (B i).symm (z i)) := by
  simp only [sx,sy]
  conv_lhs => rhs; arg 1; ext i; rw [repr]
  conv_rhs => rhs; arg 1; ext i; rw [repr]
  exact ⟨rfl,rfl⟩

theorem lin_eq (X : ℕ → QuadField) (m z : ℕ → Point) :
    (phys X m).lin (sx z) (sy z) = sx (fun i => (X i).fderivCLM (m i) (z i)) ∧
    (phys X m).aux (sx z) (sy z) = sy (fun i => (X i).fderivCLM (m i) (z i)) := by
  simp only [sx,sy]
  conv_lhs => rhs; arg 1; ext i; rw [lin_repr]
  conv_rhs => rhs; arg 1; ext i; rw [lin_repr]
  exact ⟨rfl,rfl⟩

theorem lift_frame (hr : ∀ n, Reduction (X n) (m n) (C n) (p n) (B n)) :
    Frame (phys X m) (model p) (axes B) (rate X m) := by
  have H (z : ℕ → Point) :=
    fun i => (hr i).linear (z i)
  have K (z : ℕ → Point) :=
    fun i => (hr i).quadratic (z i)
  refine ⟨axes_ne B,?_,?_,?_,?_⟩
  all_goals
    intro x y
    obtain ⟨x,rfl⟩ := Hyperreal.ofSeq_surjective x
    obtain ⟨y,rfl⟩ := Hyperreal.ofSeq_surjective y
    let z : ℕ → Point := fun i => (x i,y i)
    have ha := axis_eq B z
    have hd := lin_eq X m z
    have hf : (phys X m).first (sx z) (sy z) = sx (fun i => quad (X i) (z i)) := rfl
    have hg : (phys X m).second (sx z) (sy z) = sy (fun i => quad (X i) (z i)) := rfl
    have hx : Hyperreal.ofSeq x = sx z := rfl
    have hy : Hyperreal.ofSeq y = sy z := rfl
    rw [hx,hy,ha.1,ha.2]
  · rw [hd.1,hd.2,(axis_eq _ _).1]
    exact seq_eq (Eventually.of_forall fun i => congrArg Prod.fst (H z i))
  · rw [hd.1,hd.2,(axis_eq _ _).2]
    exact seq_eq (Eventually.of_forall fun i => congrArg Prod.snd (H z i))
  · rw [hf,hg,(axis_eq _ _).1]
    refine seq_eq (Eventually.of_forall fun i => ?_)
    have hh := congrArg Prod.fst (K z i)
    simp [quad,normalField] at hh
    simpa [sub_eq_add_neg] using! hh
  rw [hf,hg,(axis_eq _ _).2]
  exact seq_eq (Eventually.of_forall fun i => congrArg Prod.snd (K z i))

end DH5.Window
end
