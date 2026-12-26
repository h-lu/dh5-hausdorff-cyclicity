module

public import Solution.ShotPath

/-! ### Smooth dependence of the shooting value on the field, start time and start value -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.System

open Scalar
variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    {F : System Λ} {b : ℝ} {z : Data Λ}

theorem Good.persistence (h : F.Good b z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (F.shoot b) z ∧ ∀ᶠ w in 𝓝 z, F.Good b w := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨l,r,v,hl,hr,hv,he⟩ := hu.2.extend min_le_max (F.slice_open _) (F.slice_smooth _)
  have hs : uIcc z.2.1 b ⊆ Ioo l r := fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  obtain ⟨φ,hφ⟩ := exists_run F.opened F.smooth (q := z.1) (u := v) (hs left_mem_uIcc)
    (fun s ht => (hv s ht).1) (fun s ht => (hv s ht).2)
  have hz : (z.1,z.2.1,v z.2.1) = z := by rw [he left_mem_uIcc,hu.1]
  have hsm (t : ℝ) (ht : t ∈ uIcc z.2.1 b) :
      ContDiffAt ℝ (⊤ : ℕ∞) (uncurry φ) (t,z) := by
    simpa only [hz] using hφ.smooth t (hs ht)
  have hn := hφ.near
  rw [hz] at hn
  let T := fun (w : Data Λ) (i : ℝ) => i*(b-w.2.1)+w.2.1
  have ht (w : Data Λ) : uIcc w.2.1 b = T w '' Icc 0 1 := by
    rw [← segment_eq_uIcc,segment_eq_image_lineMap]; rfl
  have hne : ∀ᶠ w in 𝓝 z, ∀ i ∈ Icc (0:ℝ) 1,
      (w.1,T w i,φ (T w i) w) ∈ F.domain ∧ T w i-w.2.1+z.2.1 ∈ Ioo l r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro i hi
    have hh : T z i ∈ uIcc z.2.1 b := by rw [ht]; exact ⟨i,hi,rfl⟩
    have hg : ContinuousAt (fun y : Data Λ × ℝ => T y.1 y.2) (z,i) := by unfold T; fun_prop
    have hc : ContinuousAt (fun y : Data Λ × ℝ => φ (T y.1 y.2) y.1) (z,i) :=
      (hsm _ hh).continuousAt.comp (g := uncurry φ) (f := fun y : Data Λ × ℝ => (T y.1 y.2,y.1)) (hg.prodMk continuousAt_fst)
    have hd : ContinuousAt (fun y : Data Λ × ℝ => (y.1.1,T y.1 y.2,φ (T y.1 y.2) y.1)) (z,i) :=
      continuousAt_fst.fst.prodMk (hg.prodMk hc)
    have hj : ContinuousAt (fun y : Data Λ × ℝ => T y.1 y.2-y.1.2.1+z.2.1) (z,i) := by fun_prop
    refine Eventually.and (hd.eventually (eventually_mem_set.mpr (F.opened.mem_nhds ?_)))
      (hj.eventually (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ?_)))
    · have hp := hφ.path _ (hs hh)
      rw [hz] at hp
      dsimp only
      rw [hp]
      exact (hv _ (Ioo_subset_Icc_self (hs hh))).1
    simpa only [sub_add_cancel] using hs hh
  have hp : ∀ᶠ w in 𝓝 z, F.Path b w (fun t => φ t w) := by
    filter_upwards [hn,hne] with w hw hm
    refine ⟨hw.1,fun t ht' => ?_⟩
    change t ∈ uIcc w.2.1 b at ht'
    rw [ht] at ht'
    obtain ⟨i,hi,rfl⟩ := ht'
    exact ⟨(hm i hi).1,hw.2 _ (hm i hi).2⟩
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (φ b) z :=
    (hsm b right_mem_uIcc).comp z (g := uncurry φ) (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hc.congr_of_eventuallyEq (hp.mono fun _ hw => hw.exit),hp.mono fun _ hw => hw.good⟩

theorem Good.cont (h : F.Good b z) : ContinuousAt (F.shoot b) z :=
  h.persistence.1.continuousAt

end DH5.Three.System
end
