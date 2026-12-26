module

public import Solution.ScalarJet

/-! ### Smooth local flow around any compact solution with regular endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]

abbrev Data (Λ : Type) := Λ × ℝ × ℝ
abbrev Map (Λ : Type) := ℝ → Data Λ → ℝ

structure Run (f : Λ → Eqn) (q : Λ) (a l r : ℝ) (u : ℝ → ℝ) (φ : Map Λ) : Prop where
  path : ∀ t ∈ Ioo l r, φ t (q,a,u a) = u t
  smooth : ∀ t ∈ Ioo l r, ContDiffAt ℝ (⊤ : ℕ∞) (uncurry φ) (t,q,a,u a)
  near : ∀ᶠ z in 𝓝 (q,a,u a), φ z.2.1 z = z.2.2 ∧
    ∀ t, t-z.2.1+a ∈ Ioo l r → HasDerivAt (fun s => φ s z) (f z.1 t (φ t z)) t

variable {l r a b : ℝ} {u : ℝ → ℝ} {f : Λ → Eqn} {q : Λ} {φ : Map Λ}

theorem exists_run {U : Set (Data Λ)} (ho : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Data Λ => f z.1 z.2.1 z.2.2) U)
    (ha : a ∈ Ioo l r) (hm : ∀ t ∈ Icc l r, (q,t,u t) ∈ U)
    (hu : ∀ t ∈ Icc l r, HasDerivAt u (f q t (u t)) t) :
    ∃ φ, Run f q a l r u φ := by
  let g : Data Λ → Point := fun z => (1,f z.1 z.2.1 z.2.2)
  let v := fun t : ℝ => (a+t,u (a+t))
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) g U := contDiffOn_const.prodMk hf
  have hl : l-a < 0 := sub_neg.mpr ha.1
  have hr : 0 < r-a := sub_pos.mpr ha.2
  have h₀ : v 0 = (a,u a) := by simp [v]
  have hm' (t) (ht : t ∈ Icc (l-a) (r-a)) : (q,v t) ∈ U :=
    hm (a+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hd (t) (ht : t ∈ Icc (l-a) (r-a)) :
      HasDerivWithinAt v (g (q,v t)) (Icc (l-a) (r-a)) t := by
    have h := (hasDerivAt_id' t).const_add a
    have h' := (hu (a+t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩).scomp t h
    rw [one_smul] at h'
    exact (h.prodMk h').hasDerivWithinAt
  obtain ⟨S⟩ := exists_parametricODESolution hl.le hr.le ho hg hm' h₀ hd
  let c := clampIcc (l-a) (r-a) (hl.le.trans hr.le)
  let ψ := fun t z => S.solMap z (c t)
  let Φ := fun t (z : Data Λ) => (ψ (t-z.2.1) z).2
  have ht (t) (h : t ∈ Ioo l r) : t-a ∈ Ioo (l-a) (r-a) :=
    by constructor <;> linarith only [h.1,h.2]
  refine ⟨Φ,fun t h => ?_,fun t h => ?_,?_⟩
  · dsimp only [Φ,ψ]
    rw [S.solMap_self,show (c (t-a) : ℝ) = t-a from clampIcc_of_mem _ (Ioo_subset_Icc_self (ht t h))]
    dsimp [v]; rw [add_sub_cancel]
  · have hc := parametricODESolution_joint_contDiffAt hl hr ho hg hm' h₀ hd S (ht t h)
    let m := fun z : ℝ × Data Λ => (z.1-z.2.2.1,z.2)
    exact (hc.comp (t,q,a,u a) (show ContDiffAt ℝ (⊤ : ℕ∞) m _ by unfold m; fun_prop)).snd
  filter_upwards [S.solMap_zero,S.solMap_derivWithin] with z hz hz'
  have hzero : ψ 0 z = z.2 := by
    unfold ψ
    rw [show c 0 = ⟨0,hl.le,hr.le⟩ from Subtype.ext (clampIcc_of_mem _ ⟨hl.le,hr.le⟩)]
    exact hz hl.le hr.le
  have hder (s : ℝ) (hs : s ∈ Ioo (l-a) (r-a)) :
      HasDerivAt (fun t => ψ t z) (g (z.1,ψ s z)) s := by
    have hh := hz' (hl.le.trans hr.le) (c s)
    have hc : (c s : ℝ) = s := clampIcc_of_mem _ (Ioo_subset_Icc_self hs)
    change HasDerivWithinAt (fun t => ψ t z) (g (z.1,ψ s z)) _ (c s : ℝ) at hh
    rw [hc] at hh
    exact hh.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  constructor
  · dsimp only [Φ]; rw [sub_self,hzero]
  intro t ht'
  have hs : t-z.2.1 ∈ Ioo (l-a) (r-a) := by
    constructor <;> linarith only [ht'.1,ht'.2]
  have hv : (ψ (t-z.2.1) z).1 = t := by
    have hh : uIcc 0 (t-z.2.1) ⊆ Ioo (l-a) (r-a) := fun _ hi =>
      ⟨(lt_min hl hs.1).trans_le hi.1,hi.2.trans_lt (max_lt hr hs.2)⟩
    have ht₁ (s) (h : s ∈ uIcc 0 (t-z.2.1)) :
        HasDerivAt (fun r => (ψ r z).1) 1 s := (hder s (hh h)).fst
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (1:ℝ))
      ht₁ intervalIntegrable_const
    simp [hzero] at hi
    linarith only [hi]
  have ht₂ : HasDerivAt (fun s => (ψ s z).2) (f z.1 t (Φ t z)) (t-z.2.1) := by
    have hh := (hder _ hs).snd
    dsimp only [g] at hh
    rw [hv] at hh
    exact hh
  simpa only [mul_one] using! ht₂.comp t ((hasDerivAt_id' t).sub_const z.2.1)

end DH5.Scalar
end
