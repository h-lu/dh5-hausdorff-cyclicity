module

public import Solution.Extension
public import Solution.Confinement

/-! ### A canonical scalar transfer, independent of the chosen local flow -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace DH5.Scalar

def regular (F : Eqn) : Set Point := {q | DRR.Scalar.Nice F q}

def Path (F : Eqn) (a b x : ℝ) (u : ℝ → ℝ) :=
  u a = x ∧ Trace (regular F) F (min a b) (max a b) u

def path (F : Eqn) (a b x : ℝ) : ℝ → ℝ :=
  open Classical in if h : ∃ u, Path F a b x u then h.choose else fun _ => 0

def transfer (F : Eqn) (a b x : ℝ) := path F a b x b

variable {F φ : Eqn} {a b x : ℝ} {u v : ℝ → ℝ}

theorem Path.cont (hu : Path F a b x u) : ContinuousOn u (uIcc a b) :=
  fun t ht => (hu.2 t ht).2.continuousAt.continuousWithinAt

theorem Path.unique (hu : Path F a b x u) (hv : Path F a b x v) :
    EqOn u v (uIcc a b) := by
  let K := (fun t => (t,u t)) '' uIcc a b ∪ (fun t => (t,v t)) '' uIcc a b
  have hk : IsCompact K := (isCompact_uIcc.image_of_continuousOn
    (continuousOn_id.prodMk hu.cont)).union (isCompact_uIcc.image_of_continuousOn
    (continuousOn_id.prodMk hv.cont))
  have hn : ∀ q ∈ K, DRR.Scalar.Nice F q := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact (hu.2 t ht).1
    exact (hv.2 t ht).1
  obtain ⟨C,hC⟩ := DRR.Scalar.Nice.compact_lip hk hn
  have hu' : ∀ t ∈ uIcc a b, HasDerivAt u (F t (u t)) t ∧ (t,u t) ∈ K :=
    fun t ht => ⟨(hu.2 t ht).2,Or.inl ⟨t,ht,rfl⟩⟩
  have hv' : ∀ t ∈ uIcc a b, HasDerivAt v (F t (v t)) t ∧ (t,v t) ∈ K :=
    fun t ht => ⟨(hv.2 t ht).2,Or.inr ⟨t,ht,rfl⟩⟩
  have h₁ := hu.cont
  have h₂ := hv.cont
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hu' hv' h₁ h₂ ⊢
    exact ODE_solution_unique_of_mem_Icc_right (s := fun t => {x | (t,x) ∈ K})
      (fun t _ => DRR.Scalar.vertical_lip hC t) h₁
      (fun t ht => (hu' t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => (hu' t (Ico_subset_Icc_self ht)).2) h₂
      (fun t ht => (hv' t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
      (fun t ht => (hv' t (Ico_subset_Icc_self ht)).2) (hu.1.trans hv.1.symm)
  rw [uIcc_of_ge h] at hu' hv' h₁ h₂ ⊢
  exact ODE_solution_unique_of_mem_Icc_left (s := fun t => {x | (t,x) ∈ K})
    (fun t _ => DRR.Scalar.vertical_lip hC t) h₁
    (fun t ht => (hu' t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hu' t (Ioc_subset_Icc_self ht)).2) h₂
    (fun t ht => (hv' t (Ioc_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => (hv' t (Ioc_subset_Icc_self ht)).2) (hu.1.trans hv.1.symm)

theorem Path.select (hu : Path F a b x u) : Path F a b x (path F a b x) := by
  have h : ∃ u, Path F a b x u := ⟨u,hu⟩
  rw [path,dite_eq_left h]
  exact h.choose_spec

theorem Path.end_eq (hu : Path F a b x u) : transfer F a b x = u b :=
  hu.select.unique hu right_mem_uIcc

theorem Passage.paths (h : Passage F a b x φ)
    (hn : ∀ t ∈ uIcc a b, (t,φ t x) ∈ regular F) :
    ∀ᶠ z in 𝓝 x, Path F a b z (fun t => φ t z) := by
  have hr : ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc a b, (t,φ t z) ∈ regular F := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : ContinuousAt (fun y : Point => (y.2,φ y.2 y.1)) (x,t) :=
      continuousAt_snd.prodMk ((h.smooth _ ht).continuousAt.comp (x := (x,t)) (g := uncurry φ) (f := fun z : Point => (z.2,z.1))
        (continuousAt_snd.prodMk continuousAt_fst))
    exact hc.eventually ((show ContDiffAt ℝ 1 (uncurry F) (t,φ t x) from hn t ht).eventually
      (by simp))
  filter_upwards [h.start,h.nearby,hr] with z hz hs ht
  exact ⟨hz,fun t he => ⟨ht t he,hs t he⟩⟩

theorem Passage.germ (h : Passage F a b x φ)
    (hn : ∀ t ∈ uIcc a b, (t,φ t x) ∈ regular F) :
    transfer F a b =ᶠ[𝓝 x] φ b := (h.paths hn).mono fun _ hz => hz.end_eq

theorem Trace.germ {U : Set Point} (h : Trace U F (min a b) (max a b) u)
    (ho : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U) :
    ∃ ψ, Passage F a b (u a) ψ ∧ (∀ t ∈ uIcc a b, ψ t (u a) = u t) ∧
      transfer F a b =ᶠ[𝓝 (u a)] ψ b := by
  obtain ⟨φ,hφ,he⟩ := h.passage ho hf
  refine ⟨φ,hφ,he,hφ.germ (fun t ht => ?_)⟩
  rw [he t ht]
  exact (ho.contDiffOn_iff.mp hf (h t ht).1).of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))

end DH5.Scalar
end
