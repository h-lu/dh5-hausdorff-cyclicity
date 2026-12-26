module

public import Solution.ExampleGoals

/-! ### A canonical shooting value on a regular chart, in either direction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

open Scalar

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

structure System (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] where
  rhs : Λ → Eqn
  domain : Set (Data Λ)
  opened : IsOpen domain
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Data Λ => rhs z.1 z.2.1 z.2.2) domain

namespace System
variable (F : System Λ)

def slice (p : Λ) := {z : Point | (p,z) ∈ F.domain}

def Path (b : ℝ) (z : Data Λ) (u : ℝ → ℝ) :=
  u z.2.1 = z.2.2 ∧ Trace (F.slice z.1) (F.rhs z.1) (min z.2.1 b) (max z.2.1 b) u

def Good (b : ℝ) (z : Data Λ) := ∃ u, F.Path b z u

def shoot (b : ℝ) (z : Data Λ) :=
  open Classical in if h : F.Good b z then h.choose b else (0:ℝ)

theorem slice_open (p : Λ) : IsOpen (F.slice p) :=
  F.opened.preimage (continuous_const.prodMk continuous_id)

theorem slice_smooth (p : Λ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (F.rhs p)) (F.slice p) :=
  F.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => h)

theorem nice (p : Λ) {r : Point} (hr : (p,r) ∈ F.domain) :
    DRR.Scalar.Nice (F.rhs p) r :=
  ((F.slice_open p).contDiffOn_iff.mp (F.slice_smooth p) hr).of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))

variable {F} {b a x : ℝ} {q : Λ} {z : Data Λ} {u v : ℝ → ℝ}

theorem Path.at_time (h : F.Path b z u) {t : ℝ} (ht : t ∈ uIcc z.2.1 b) :
    (z.1,t,u t) ∈ F.domain ∧ HasDerivAt u (F.rhs z.1 t (u t)) t := h.2 t ht

theorem Path.cont (h : F.Path b z u) : ContinuousOn u (uIcc z.2.1 b) :=
  fun _ ht => (h.at_time ht).2.continuousAt.continuousWithinAt

theorem Path.unique (h : F.Path b z u) (k : F.Path b z v) : EqOn u v (uIcc z.2.1 b) := by
  let K := (fun t => (t,u t)) '' uIcc z.2.1 b ∪ (fun t => (t,v t)) '' uIcc z.2.1 b
  have hk : IsCompact K := (isCompact_uIcc.image_of_continuousOn
    (continuousOn_id.prodMk h.cont)).union (isCompact_uIcc.image_of_continuousOn
    (continuousOn_id.prodMk k.cont))
  have hn : ∀ r ∈ K, DRR.Scalar.Nice (F.rhs z.1) r := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact F.nice _ (h.at_time ht).1
    exact F.nice _ (k.at_time ht).1
  obtain ⟨C,hC⟩ := DRR.Scalar.Nice.compact_lip hk hn
  have hh : u z.2.1 = v z.2.1 := h.1.trans k.1.symm
  rcases le_total z.2.1 b with ha|ha
  · have he : u (min z.2.1 b) = v (min z.2.1 b) := by rwa [min_eq_left ha]
    exact ODE_solution_unique_of_mem_Icc_right (s := fun t => {y | (t,y) ∈ K})
      (fun t _ => DRR.Scalar.vertical_lip hC t) h.cont
      (fun _ ht => (h.at_time (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) k.cont
      (fun _ ht => (k.at_time (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) he
  have he : u (max z.2.1 b) = v (max z.2.1 b) := by rwa [max_eq_left ha]
  exact ODE_solution_unique_of_mem_Icc_left (s := fun t => {y | (t,y) ∈ K})
    (fun t _ => DRR.Scalar.vertical_lip hC t) h.cont
    (fun _ ht => (h.at_time (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t,Ioc_subset_Icc_self ht,rfl⟩) k.cont
    (fun _ ht => (k.at_time (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t,Ioc_subset_Icc_self ht,rfl⟩) he

theorem Path.good (h : F.Path b z u) : F.Good b z := ⟨u,h⟩

theorem Path.exit (h : F.Path b z u) : F.shoot b z = u b := by
  rw [shoot,dite_eq_left h.good]
  exact Path.unique h.good.choose_spec h right_mem_uIcc

theorem path_iff (ha : a ≤ b) : F.Path b (q,a,x) u ↔ u a = x ∧
    ∀ t ∈ Icc a b, (q,t,u t) ∈ F.domain ∧ HasDerivAt u (F.rhs q t (u t)) t := by
  simp only [Path,min_eq_left ha,max_eq_right ha]
  rfl

end System

end DH5.Three
end
