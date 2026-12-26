module

public import Solution.Run

/-! ### Scalar passages on fixed, possibly reversed intervals -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

structure Passage (F : Eqn) (a b x : ℝ) (φ : Eqn) : Prop extends Flow F a b x φ where
  nearby : ∀ᶠ z in 𝓝 x, ∀ t ∈ uIcc a b, HasDerivAt (fun r => φ r z) (F t (φ t z)) t

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {l r a b : ℝ} {u : ℝ → ℝ} {f : Λ → Eqn} {q : Λ} {φ : Map Λ}

theorem Run.passage (h : Run f q a l r u φ) (hs : uIcc a b ⊆ Ioo l r) :
    Passage (f q) a b (u a) (fun t z => φ t (q,a,z)) := by
  have hn := (show Tendsto (fun z => (q,a,z)) (𝓝 (u a)) (𝓝 (q,a,u a)) from
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually h.near
  have ht : ∀ᶠ z in 𝓝 (u a), ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => φ s (q,a,z)) (f q t (φ t (q,a,z))) t := by
    filter_upwards [hn] with z hz
    intro t h'
    exact hz.2 t (by simpa only [sub_add_cancel] using hs h')
  refine ⟨⟨hn.mono fun _ hz => hz.1,?_,fun t h' => ht.mono fun _ hz => hz t h'⟩,ht⟩
  intro t h'
  let g := fun p : Point => (p.1,q,a,p.2)
  have hc : ContDiffAt ℝ 3 (uncurry φ) (g (t,u a)) :=
    (h.smooth t (hs h')).of_le (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  exact hc.comp (t,u a) (show ContDiffAt ℝ 3 g _ by unfold g; fun_prop)

theorem exists_passage {F : Eqn} {U : Set Point} (a b : ℝ) (ho : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U) (hm : ∀ t, (t,u t) ∈ U)
    (hu : ∀ t, HasDerivAt u (F t (u t)) t) :
    ∃ ψ, Passage F a b (u a) ψ ∧ ∀ t ∈ uIcc a b, ψ t (u a) = u t := by
  let l := min a b - 1
  let r := max a b + 1
  have hs : uIcc a b ⊆ Ioo l r := fun t ht =>
    ⟨(sub_one_lt _).trans_le ht.1,ht.2.trans_lt (lt_add_one _)⟩
  let V : Set (Data ℝ) := Prod.snd ⁻¹' U
  have hV : IsOpen V := ho.preimage continuous_snd
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Data ℝ => F p.2.1 p.2.2) V :=
    hf.comp contDiffOn_snd (fun _ h => h)
  obtain ⟨φ,hφ⟩ := exists_run (q := (0:ℝ)) (f := fun _ => F)
    hV hF (hs left_mem_uIcc) (fun s _ => hm s) (fun s _ => hu s)
  exact ⟨_,hφ.passage hs,fun t ht => hφ.path t (hs ht)⟩

end DH5.Scalar
end
