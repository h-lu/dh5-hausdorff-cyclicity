module

public import Solution.ProfileAngle

/-! ### Closing a regular radial profile in physical time -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem periodic_clock {X : QuadField} {A : ℝ → Point} {τ : ℝ → ℝ}
    (hc : ContinuousOn τ DRR.Scalar.T) (hp : ∀ t ∈ DRR.Scalar.T, 0 < τ t)
    (hd : ∀ t ∈ DRR.Scalar.T, HasDerivAt A (τ t • X.eval (A t)) t)
    (hcl : A 1 = A 0) (hn : ∃ t ∈ DRR.Scalar.T, A t ≠ A 0) :
    IsPeriodicOrbit X (A '' DRR.Scalar.T) := by
  obtain ⟨φ,h₀,hφ⟩ := DRR.clock_exists hc hp
  have h₁ : 0 < φ 1 := h₀ ▸ φ.strictMono zero_lt_one
  have hf : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h₀.symm
  have hg : φ.symm '' Icc 0 (φ 1) = DRR.Scalar.T := by rw [φ.symm.image_Icc,hf,φ.symm_apply_apply]
  rw [← hg,image_image]
  apply isPeriodicOrbit_of_closed_integral_curve h₁
  · intro t ht
    have hm : φ.symm t ∈ DRR.Scalar.T := hg ▸ mem_image_of_mem φ.symm ht
    have hu := (hp _ hm).ne'
    have hi := HasDerivAt.of_local_left_inverse (φ.symm.continuous.continuousAt (x := t))
      (hφ _ hm) hu (Eventually.of_forall φ.apply_symm_apply)
    apply HasDerivAt.hasDerivWithinAt
    simpa only [comp_apply,inv_smul_smul₀ hu] using! (hd _ hm).scomp t hi
  · simp [hf,hcl]
  obtain ⟨t,ht,he⟩ := hn
  have hl : t < 1 := ht.2.lt_of_ne fun h => he (h ▸ hcl)
  refine ⟨φ t,⟨h₀ ▸ φ.monotone ht.1,φ.strictMono hl⟩,?_⟩
  simpa [hf] using he

def lap (σ s : ℝ) := σ*(2*Real.pi)*s

theorem lap_range {σ : ℝ} (hs : sense σ) {v : Point} (hv : v ≠ 0) :
    ∃ t ∈ DRR.Scalar.T, ∃ r : ℝ, 0 < r ∧ r • compass (lap σ t) = v := by
  obtain ⟨t,r,hr,he⟩ := compass_all hv
  have hp : Periodic (fun s => compass (lap σ s)) 1 := by
    intro s
    simp only [lap,mul_add,mul_one]
    rcases hs with rfl|rfl
    · rw [one_mul]; exact compass_period _
    rw [neg_one_mul]; exact compass_period.neg _
  have hσ : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  obtain ⟨u,hu,hh⟩ := hp.exists_mem_Ioc zero_lt_one (t/(σ*(2*Real.pi))) 0
  simp only [zero_add] at hu
  refine ⟨u,⟨hu.1.le,hu.2⟩,r,hr,?_⟩
  rw [← hh,lap,mul_div_cancel₀ _ (by positivity),he]

variable {X : QuadField} {m : Point} {σ : ℝ} {R : Point → ℝ}
namespace Profile
def orbit (m : Point) (R : Point → ℝ) := range (fun t => atRay m R (compass t))

variable (h : Profile X m R)
include h
theorem ray_mem {v : Point} (hv : v ≠ 0) : atRay m R v ∈ orbit m R := by
  obtain ⟨t,r,hr,rfl⟩ := compass_all hv
  refine ⟨t,?_⟩
  simp only [atRay]
  rw [h.hom _ hr,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]

theorem lap_image (hs : sense σ) :
    (fun s => atRay m R (compass (lap σ s))) '' DRR.Scalar.T = orbit m R := by
  refine Subset.antisymm (image_subset_iff.mpr fun s _ => h.ray_mem (compass_ne _)) ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨s,hs',r,hr,he⟩ := lap_range hs (compass_ne t)
  refine ⟨s,hs',?_⟩
  simp only [atRay]
  rw [← he,h.hom _ hr,smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
end Profile

end DH5
end
