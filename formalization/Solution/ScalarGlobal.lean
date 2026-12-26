module

public import Solution.SweepBreak
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! ### Global scalar flow for a bounded Lipschitz speed -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

open scoped NNReal

theorem global_scalar {f : ℝ → ℝ} {K M : ℝ≥0} (hf : LipschitzWith K f) (hb : ∀ s, ‖f s‖ ≤ M)
    (x : ℝ) : ∃ y : ℝ → ℝ, y 0 = x ∧ ∀ t, HasDerivAt y (f (y t)) t := by
  have H (r : ℝ) : ∃ u : ℝ → ℝ, u 0 = x ∧ ∀ t ∈ Ioo (-|r|) |r|, HasDerivAt u (f (u t)) t := by
    let t₀ : Icc (-|r|) |r| := ⟨0,neg_nonpos.mpr (abs_nonneg r),abs_nonneg r⟩
    let D := ((M:ℝ)*|r|).toNNReal
    have he : IsPicardLindelof (fun _ => f) t₀ x D 0 M K := by
      refine ⟨fun _ _ => hf.lipschitzOnWith,fun _ _ => continuousOn_const,fun _ _ s _ => hb s,?_⟩
      simp only [t₀,sub_zero,zero_sub,neg_neg,max_self,NNReal.coe_zero]
      exact Real.le_coe_toNNReal _
    obtain ⟨u,hu,hd⟩ := he.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u,hu,fun t ht => (hd _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu hd using H
  have he (t r : ℝ) (ht : |t| < |r|) : u (|t|+1) t = u r t := by
    let d := min (|t|+1) |r|
    have hh : |t| < d := lt_min (lt_add_one _) ht
    have hp := (abs_nonneg _).trans_lt hh
    have hi : Ioo (-d) d ⊆ Ioo (-|(|t|+1)|) (|(|t|+1)|) := by
      rw [abs_of_pos (by positivity : 0 < |t|+1)]
      exact Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have hj : Ioo (-d) d ⊆ Ioo (-|r|) |r| :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (v := fun _ => f)
      (fun _ _ => hf.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-d) d from ⟨neg_lt_zero.mpr hp,hp⟩)
      (fun _ ht => ⟨hd _ _ (hi ht),trivial⟩) (fun _ ht => ⟨hd _ _ (hj ht),trivial⟩)
      ((hu _).trans (hu _).symm) (show t ∈ Ioo (-d) d from abs_lt.mp hh)
  refine ⟨fun t => u (|t|+1) t,hu _,fun t => ?_⟩
  have hh : |t| < |(|t|+1)| := by rw [abs_of_pos (by positivity : 0 < |t|+1)]; linarith
  have hl := abs_lt.mp hh
  exact (hd _ t hl).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hl.1 hl.2)
    fun s hs => he _ _ (abs_lt.mpr hs))

end DH5
end
