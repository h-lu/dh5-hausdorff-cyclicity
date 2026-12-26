module

public import Solution.Passage

/-! ### Extension at the endpoints of a compact time interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace DH5.Scalar

def Trace (U : Set Point) (F : Eqn) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, (t,u t) ∈ U ∧ HasDerivAt u (F t (u t)) t

variable {U : Set Point} {F : Eqn} {a b c d x : ℝ} {u v : ℝ → ℝ}

theorem Trace.join (hu : Trace U F a b u) (hv : Trace U F b c v)
    (hab : a ≤ b) (hbc : b ≤ c) (he : u b = v b) :
    ∃ w, Trace U F a c w ∧ EqOn w u (Icc a b) ∧ EqOn w v (Icc b c) := by
  let w := fun t => if t ≤ b then u t else v t
  have hL : EqOn w u (Iic b) := fun _ ht => ite_eq_left ht
  have hR : EqOn w v (Ici b) := by
    intro t ht
    rcases (show b ≤ t from ht).eq_or_lt with rfl | hl
    · exact (ite_eq_left le_rfl).trans he
    exact ite_eq_right hl.not_ge
  refine ⟨w,?_,fun _ ht => hL ht.2,fun _ ht => hR ht.1⟩
  intro t ht
  rcases lt_trichotomy t b with hl|rfl|hr
  · rw [hL hl.le]
    have h := hu t ⟨ht.1,hl.le⟩
    exact ⟨h.1,h.2.congr_of_eventuallyEq (eventually_of_mem (Iic_mem_nhds hl) fun _ hs => hL hs)⟩
  · have h₁ := hu t ⟨hab,le_rfl⟩
    have h₂ := (hv t ⟨le_rfl,hbc⟩).2
    rw [← he] at h₂
    rw [hL le_rfl]
    have hd := (h₁.2.hasDerivWithinAt.congr hL (hL le_rfl)).union
      (h₂.hasDerivWithinAt.congr hR (hR le_rfl))
    exact ⟨h₁.1,hd.hasDerivAt (by simp)⟩
  rw [hR hr.le]
  have h := hv t ⟨hr.le,ht.2⟩
  exact ⟨h.1,h.2.congr_of_eventuallyEq (eventually_of_mem (Ici_mem_nhds hr) fun _ hs => hR hs)⟩

theorem exists_trace (ho : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hm : (a,x) ∈ U) :
    ∃ l r u, a ∈ Ioo l r ∧ u a = x ∧ Trace U F l r u := by
  let g := fun z : Point => ((1:ℝ),F z.1 z.2)
  have hc : ContDiffAt ℝ 1 g (a,x) :=
    contDiffAt_const.prodMk ((ho.contDiffOn_iff.mp hf hm).of_le
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top)))
  obtain ⟨v,he,ε,hε,hd⟩ := hc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ a
  have ht : a ∈ Ioo (a-ε) (a+ε) := ⟨by linarith,by linarith⟩
  have hV : ∀ᶠ t in 𝓝 a, v t ∈ U := (hd a ht).continuousAt (ho.mem_nhds (by rwa [he]))
  obtain ⟨δ,hδ,hk⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ioo_mem_nhds ht.1 ht.2) hV)
  refine ⟨a-δ/2,a+δ/2,fun t => (v t).2,⟨by linarith,by linarith⟩,congrArg Prod.snd he,?_⟩
  intro t h
  have hs (s : ℝ) (hs : s ∈ uIcc a t) :
      s ∈ Ioo (a-ε) (a+ε) ∧ v s ∈ U := by
    apply hk
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have hh := uIcc_subset_Icc ⟨(by linarith : a-δ/2 ≤ a),(by linarith : a ≤ a+δ/2)⟩ h hs
    constructor <;> linarith only [hh.1,hh.2,hδ]
  have hv (s) (h' : s ∈ uIcc a t) : HasDerivAt (fun r => (v r).1) 1 s :=
    (hd s (hs s h').1).fst
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (1:ℝ))
    hv intervalIntegrable_const
  simp [he] at hi
  have he' : (v t).1 = t := by linarith only [hi]
  have hm' := (hs t right_mem_uIcc).2
  have hd' : HasDerivAt (fun s => (v s).2) (F (v t).1 (v t).2) t :=
    (hd t (hs t right_mem_uIcc).1).snd
  rw [he'] at hd'
  exact ⟨by rw [show (t,(v t).2) = v t from Prod.ext he'.symm rfl]; exact hm',hd'⟩

theorem Trace.extend (h : Trace U F a b u) (hab : a ≤ b) (ho : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U) :
    ∃ l r v, l < a ∧ b < r ∧ Trace U F l r v ∧ EqOn v u (Icc a b) := by
  obtain ⟨l,_,z,hl,hz,h₁⟩ := exists_trace ho hf (h a (left_mem_Icc.mpr hab)).1
  obtain ⟨_,r,w,hr,hw,h₂⟩ := exists_trace ho hf (h b (right_mem_Icc.mpr hab)).1
  have hL : Trace U F l a z := fun t ht => h₁ t ⟨ht.1,ht.2.trans hl.2.le⟩
  have hR : Trace U F b r w := fun t ht => h₂ t ⟨hr.1.le.trans ht.1,ht.2⟩
  obtain ⟨s,hs,_,he⟩ := hL.join h hl.1.le hab hz
  obtain ⟨v,hv,h',_⟩ := hs.join hR (hl.1.le.trans hab) hr.2.le
    ((he (right_mem_Icc.mpr hab)).trans hw.symm)
  exact ⟨l,r,v,hl.1,hr.2,hv,fun _ ht => (h' ⟨hl.1.le.trans ht.1,ht.2⟩).trans (he ht)⟩

theorem Trace.passage (h : Trace U F (min a b) (max a b) u) (ho : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U) :
    ∃ ψ, Passage F a b (u a) ψ ∧ ∀ t ∈ uIcc a b, ψ t (u a) = u t := by
  obtain ⟨l,r,v,hl,hr,hv,he⟩ := h.extend min_le_max ho hf
  have hs : uIcc a b ⊆ Ioo l r := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  let V : Set (Data ℝ) := Prod.snd ⁻¹' U
  have hV : IsOpen V := ho.preimage continuous_snd
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Data ℝ => F p.2.1 p.2.2) V :=
    hf.comp contDiffOn_snd (fun _ h => h)
  obtain ⟨φ,hφ⟩ := exists_run (q := (0:ℝ)) (f := fun _ => F) (u := v)
    hV hF (hs left_mem_uIcc) (fun s ht => (hv s ht).1) (fun s ht => (hv s ht).2)
  rw [← he left_mem_uIcc]
  exact ⟨_,hφ.passage hs,fun t ht => (hφ.path t (hs ht)).trans (he ht)⟩

end DH5.Scalar
end
