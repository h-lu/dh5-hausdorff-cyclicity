module

public import Solution.RotationNeighborhood

/-! ### Selecting one subsequence for all five possibly unrelated orbits -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {ξ : ℝ} {η : ℕ → ℝ} {X : ℕ → QuadField} {m : ℕ → Point} {I : ℕ → Set ℝ}

theorem exclude (hξ : 0 < ξ) (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ n, Obstruction ξ (η n) (X n) (m n) (I n)) : False := by
  have hx : Tendsto X atTop (𝓝 base) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).small.le) hη
  have hm := (mark_limit hx (m := m) (Eventually.of_forall fun n => (h n).localZ)).1
  have hd : Tendsto (fun i => span (I i)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (h n).narrow.1.le)
      (fun n => (h n).narrow.2) ?_,Eventually.of_forall fun n => (h n).narrow.1⟩
    simpa using! hη.const_mul 2
  have hb (j : Fin 5) : Tendsto (fun i => pick (I i) j) atTop (𝓝 0) :=
    abs_bound_zero hη (Eventually.of_forall fun i => ((h i).nodes j).le)
  choose C p B ht using fun i j => (h i).trials j
  let f := fun i j => (p i j).a₁
  have hf (n : ℕ) : f n ∈ Icc (fun _ : Fin 5 => (-10:ℝ)) (fun _ => 10) := by
    have hh := fun j => abs_le.mp (ht n j).bounds.2.1
    exact ⟨fun j => (hh j).1,fun j => (hh j).2⟩
  obtain ⟨q,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq hf
  have hφ' := hφ.tendsto_atTop
  let β := fun j i => pick (I (φ i)) j
  let d := fun i => span (I (φ i))
  have hd' : Tendsto d atTop (𝓝[>] 0) := hd.comp hφ'
  have hb' (j : Fin 5) : Tendsto (β j) atTop (𝓝 0) := (hb j).comp hφ'
  have he := tendsto_nhdsWithin_iff.mp hd'
  refine five (phys_lim (hx.comp hφ') (hm.comp hφ')) (seq_pos (f := d) he.2).ne'
    (seq_lim he.1).bdd (t := fun j => tangent (β j)) ?_ ?_
  · intro j
    exact test (hx.comp hφ') (hm.comp hφ') (hb' j) hd' hξ
      (p := fun i => p (φ i) j) (C := fun i => C (φ i) j) (B := fun i => B (φ i) j)
      (fun i => ht (φ i) j) (tendsto_pi_nhds.mp ha j)
      (Eventually.of_forall fun i => (h (φ i)).width j)
  intro j k hj
  exact tan_gap (node_ne hj) (hb' j) (hb' k) hd' fun i => by unfold β pick d; ring

theorem clear (hξ : 0 < ξ) :
    ∀ᶠ η in 𝓝[>] 0, ∀ X m I, ¬ Obstruction ξ η X m I := by
  by_contra h
  obtain ⟨η,hη,h⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at h
  choose X m I hh using h
  exact exclude hξ (tendsto_nhdsWithin_iff.mp hη).1 hh

end DH5.Window
end
