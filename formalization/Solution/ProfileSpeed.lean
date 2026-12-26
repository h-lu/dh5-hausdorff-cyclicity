module

public import Solution.ScalarGlobal

/-! ### The angular speed of a compactified profile has a complete flow -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Profile

open scoped NNReal

def velocity (X : QuadField) (m : Point) (q : Point × ℝ) :=
  det2 q.1 (liftedField X m q.1 q.2) / ‖liftRay m q.1 q.2‖

def speed (X : QuadField) (m : Point) (R : Point → ℝ) (θ : ℝ) :=
  velocity X m (compass θ,R (compass θ))

theorem smooth_velocity (X : QuadField) (m : Point) {q : Point × ℝ} (hq : q.1 ≠ 0) :
    ContDiffAt ℝ 1 (velocity X m) q := by
  have hh := lift_pos m hq q.2
  unfold velocity
  refine ContDiffAt.div ?_ ?_ hh.ne'
  · dsimp [det2,liftedField,quad]
    fun_prop
  simp only [liftRay,vec_norm] at hh ⊢
  apply ContDiffAt.sqrt
  · fun_prop
  exact (Real.sqrt_pos.mp hh).ne'

variable {X : QuadField} {m : Point} {R : Point → ℝ}
variable (h : Profile X m R)
include h

theorem complete (x : ℝ) : ∃ θ : ℝ → ℝ, θ 0 = x ∧ ∀ t, HasDerivAt θ (speed X m R (θ t)) t := by
  let K := range (fun z : Circle => (direction z,R (direction z)))
  have hk : IsCompact K := isCompact_range (dir_cont.prodMk (h.cont.comp dir_cont))
  have hl : LocallyLipschitzOn K (velocity X m) := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨C,U,hU,hC⟩ := (smooth_velocity X m (q := (direction z,R (direction z)))
      (dir_ne z)).exists_lipschitzOnWith
    exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hC⟩
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk hl
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hC.continuousOn
  let g := fun t => (compass t,R (compass t))
  have hg (t : ℝ) : g t ∈ K := by
    obtain ⟨z,hz⟩ := exists_dir (compass_size t)
    exact ⟨z,by simp only [hz,g]⟩
  have hv : LipschitzWith 1 compass := by
    simpa only [max_self] using! Real.lipschitzWith_cos.prodMk Real.lipschitzWith_sin
  have hh := hv.prodMk (h.lip.comp hv)
  have hu : LipschitzWith (C*max 1 (Real.toNNReal (2*size R)*1)) (speed X m R) :=
    fun t s => (hC (hg t) (hg s)).trans (by
      rw [ENNReal.coe_mul,mul_assoc]
      exact mul_le_mul_right (hh t s) _)
  exact global_scalar (M := B.toNNReal) hu (fun t => (hB _ (hg t)).trans (Real.le_coe_toNNReal _)) x

omit h in
theorem lip_d_zero {K : ℝ≥0} {v : ℝ → Point} (hL : LipschitzWith K R)
    {t : ℝ} (hv : HasDerivAt v 0 t) : HasDerivAt (fun s => R (v s)) 0 t := by
  rw [hasDerivAt_iff_tendsto] at hv ⊢
  simp only [smul_zero,sub_zero] at hv ⊢
  have hh := hv.const_mul (K:ℝ)
  rw [mul_zero] at hh
  apply squeeze_zero (fun _ => by positivity) _ hh
  intro u
  rw [mul_left_comm (K:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [dist_eq_norm] using hL.dist_le_mul (v u) (v t)

end DH5.Profile
end
