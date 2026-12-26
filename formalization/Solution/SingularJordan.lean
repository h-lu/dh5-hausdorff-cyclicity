module

public import Solution.SphereDynamics

/-! ### The full singular Jordan curve at the break -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Profile

theorem sky_mem (m : Point) (R : Point → ℝ) (t : ℝ) :
    sky m R (compass t) ∈ image m R := by
  obtain ⟨z,hz⟩ := exists_dir (compass_size t)
  exact ⟨z,by rw [arc,hz]⟩

theorem jordan {X : QuadField} {m : Point} {R : Point → ℝ} {σ : ℝ}
    (h : Closed X m σ R) (hs : sense σ) (hz : X.eval m = 0)
    (hn : ¬ Full X m σ R) : singularJordan X (image m R) := by
  refine ⟨range_nonempty _,isCompact_range h.arc_cont,?_,⟨_,h.arc_cont,injective m R,rfl⟩,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    refine ⟨sky_norm (dir_ne z),?_⟩
    rw [arc,sky_height]
    exact mul_nonneg (by positivity) (h.nn _)
  · obtain ⟨a,ha⟩ := stopped h hs hn
    refine ⟨_,sky_mem m R a,?_⟩
    have h₀ : HasDerivAt (fun _ => a) (speed X m R a) (0:ℝ) := by
      rw [rate,ha,zero_div]
      exact hasDerivAt_const _ _
    exact (h.sky_time (θ := fun _ => a) hz h₀).unique (hasDerivAt_const (0:ℝ) (sky m R (compass a)))
  rintro _ ⟨z,rfl⟩
  obtain ⟨θ,h₀,hh⟩ := h.complete (z:ℂ).arg
  exact ⟨fun t => sky m R (compass (θ t)),by simp only [h₀,compass_arg,arc],
    fun t => ⟨sky_mem _ _ _,h.sky_time hz (hh t)⟩⟩

end DH5.Profile
end
