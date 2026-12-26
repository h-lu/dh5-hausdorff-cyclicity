module

public import Solution.Physical

/-! ### A regular hitting time as a function of the starting coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open Variation

structure Visit (F : Eqn) (a T x : ℝ) (φ : Eqn) : Prop extends Passage F a T x φ where
  neighborhood : ∀ᶠ z : Point in 𝓝 (T,x), HasDerivAt (fun t => φ t z.2) (F z.1 (φ z.1 z.2)) z.1
  span : ∀ᶠ z : Point in 𝓝 (T,x), ∀ s ∈ uIcc a z.1,
    HasDerivAt (fun t => φ t z.2) (F s (φ s z.2)) s

variable {a b T x : ℝ} {F G H φ : Eqn} {U : Set Point} {u : ℝ → ℝ}

theorem Trace.visit (h : Trace U F (min a T) (max a T) u) (ho : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U) :
    ∃ φ, Visit F a T (u a) φ ∧ ∀ t ∈ uIcc a T, φ t (u a) = u t := by
  obtain ⟨l,r,v,hl,hr,hv,he⟩ := h.extend min_le_max ho hf
  have hs : uIcc a T ⊆ Ioo l r := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  let V : Set (Data ℝ) := Prod.snd ⁻¹' U
  have hV : IsOpen V := ho.preimage continuous_snd
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Data ℝ => F p.2.1 p.2.2) V :=
    hf.comp contDiffOn_snd (fun _ h => h)
  obtain ⟨φ,hφ⟩ := exists_run (q := (0:ℝ)) (f := fun _ => F) (u := v)
    hV hF (hs left_mem_uIcc) (fun s ht => (hv s ht).1) (fun s ht => (hv s ht).2)
  rw [← he left_mem_uIcc]
  let ψ := fun t z => φ t (0,a,z)
  have h₁ := hs left_mem_uIcc
  have h₂ := hs right_mem_uIcc
  have hn : ∀ᶠ z : Point in 𝓝 (T,v a), ∀ t ∈ uIcc a z.1,
      HasDerivAt (fun s => ψ s z.2) (F t (ψ t z.2)) t := by
    have ht : Tendsto (fun z : Point => ((0:ℝ),a,z.2)) (𝓝 (T,v a)) (𝓝 (0,a,v a)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
    have hf' : Tendsto (@Prod.fst ℝ ℝ) (𝓝 (T,v a)) (𝓝 T) := continuousAt_fst
    filter_upwards [ht.eventually hφ.near,hf' (isOpen_Ioo.mem_nhds h₂)] with z hz hm
    intro t hy
    apply hz.2
    simp only [sub_add_cancel]
    exact ⟨(lt_min h₁.1 hm.1).trans_le hy.1,hy.2.trans_lt (max_lt h₁.2 hm.2)⟩
  exact ⟨ψ,⟨hφ.passage hs,hn.mono fun _ hz => hz _ right_mem_uIcc,hn⟩,
    fun t ht => (hφ.path t (hs ht)).trans (he ht)⟩

theorem along_graph {τ : ℝ → ℝ} {v w : ℝ}
    (hc : DifferentiableAt ℝ (uncurry φ) (τ x,x)) (ht : HasDerivAt τ v x)
    (hp : HasDerivAt (fun t => φ t x) w (τ x)) :
    HasDerivAt (fun z => φ (τ z) z) (w*v+V φ (τ x) x) x := by
  have he := (dt hc).unique hp
  have hh := (dx hc).deriv
  convert! hc.hasFDerivAt.comp_hasDerivAt (f := fun t => (τ t,t)) x (ht.prodMk (hasDerivAt_id' x)) using 1
  rw [show (v,(1:ℝ)) = v • ((1:ℝ),(0:ℝ)) + ((0:ℝ),(1:ℝ)) by ext <;> simp,
    map_add,map_smul,he,smul_eq_mul,mul_comm v]
  exact congrArg _ hh

def Arrive (φ : Eqn) (T x : ℝ) (τ : ℝ → ℝ) : Prop :=
  C2 τ x ∧ τ x = T ∧ ∀ᶠ z in 𝓝 x, φ (τ z) z = φ T x

variable {τ : ℝ → ℝ}

theorem Visit.arrive (h : Visit F a T x φ) (hn : F T (φ T x) ≠ 0) :
    ∃ τ, Arrive φ T x τ := by
  let H := fun p : Point => φ p.2 p.1 - φ T x
  have hc : ContDiffAt ℝ 2 H (x,T) :=
    (((h.smooth _ right_mem_uIcc).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).comp
      (x,T) (show ContDiffAt ℝ 2 (fun p : Point => (p.2,p.1)) _ by fun_prop)).sub contDiffAt_const
  obtain ⟨τ,he,hc',hh,_⟩ := implicit_scalar hc (by norm_num) (sub_self _)
    ((h.solution right_mem_uIcc).sub_const _) hn
  exact ⟨τ,hc',he,hh.mono fun _ hz => sub_eq_zero.mp hz⟩

theorem Visit.moving (h : Visit F a T x φ) (ht : Arrive φ T x τ) :
    ∀ᶠ z in 𝓝 x, deriv τ z * F (τ z) (φ T x) = -V φ (τ z) z := by
  have hc : Tendsto (fun z => (τ z,z)) (𝓝 x) (𝓝 (T,x)) := by
    rw [← ht.2.1]; exact ht.1.continuousAt.tendsto.prodMk_nhds tendsto_id
  filter_upwards [hc.eventually h.neighborhood,
    hc.eventually ((h.smooth _ right_mem_uIcc).eventually (by simp)),
    ht.1.eventually (by simp),ht.2.2.eventually_nhds] with z hz hs hd he
  have hv := along_graph (hs.differentiableAt (by norm_num)) (C2.d hd) hz
  have h₁ := (hv.congr_of_eventuallyEq
    (show (fun r => φ (τ r) r) =ᶠ[𝓝 z] fun _ => φ T x from he).symm).unique (hasDerivAt_const _ _)
  rw [he.self_of_nhds,mul_comm] at h₁
  exact eq_neg_of_add_eq_zero_left h₁

theorem Visit.first (h : Visit F a T x φ) (ht : Arrive φ T x τ) :
    deriv τ x * F T (φ T x) = -V φ T x := by
  simpa only [ht.2.1] using (h.moving ht).self_of_nhds

theorem Visit.second (h : Visit F a T x φ) (ht : Arrive φ T x τ)
    (hp : Partials F G H a T x φ) {w : ℝ}
    (hs : HasDerivAt (fun t => F t (φ T x)) w T) :
    dd τ x * F T (φ T x) + deriv τ x * (w*deriv τ x) =
      -(G T (φ T x)*V φ T x*deriv τ x+V (V φ) T x) := by
  have hc : DifferentiableAt ℝ (uncurry (V φ)) (τ x,x) := by
    rw [ht.2.1]; exact (cont_V (n := 2) (h.smooth _ right_mem_uIcc)).differentiableAt (by norm_num)
  have hv := h.d_ode hp right_mem_uIcc
  have hh : HasDerivAt (fun t => V φ t x) (G T (φ T x) * V φ T x) (τ x) := ht.2.1.symm ▸ hv
  have hr := (along_graph hc ht.1.d hh).neg
  rw [ht.2.1] at hr
  have hl := ht.1.dd.mul (hs.comp_of_eq x ht.1.d ht.2.1.symm)
  have he := hl.unique (hr.congr_of_eventuallyEq (h.moving ht))
  simpa only [comp_apply,ht.2.1] using he

end DH5.Scalar
end
