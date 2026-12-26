module

public import Solution.Limits
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! ### Interchanging time and initial-coordinate differentiation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
namespace DH5.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ℝ → ℝ → E} {s x : ℝ}

def V (u : ℝ → ℝ → E) (s x : ℝ) : E := deriv (u s) x

theorem dx (hu : DifferentiableAt ℝ (uncurry u) (s,x)) :
    HasDerivAt (u s) (fderiv ℝ (uncurry u) (s,x) (0,1)) x :=
  hu.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))

theorem dt (hu : DifferentiableAt ℝ (uncurry u) (s,x)) :
    HasDerivAt (fun r => u r x) (fderiv ℝ (uncurry u) (s,x) (1,0)) s :=
  by exact hu.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

theorem cont_V {n : ℕ} (h : ContDiffAt ℝ (n+1 : ℕ) (uncurry u) (s,x)) :
    ContDiffAt ℝ n (uncurry (V u)) (s,x) := by
  have h' := h.fderiv_right (m := n) (by simp)
  apply (h'.clm_apply (contDiffAt_const (c := ((0:ℝ),(1:ℝ))))).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with z hz
  exact (dx (hz.differentiableAt (by simp))).deriv

theorem mixed {g : ℝ → E} {v : E} (h : ContDiffAt ℝ 2 (uncurry u) (s,x))
    (ht : ∀ᶠ z in 𝓝 x, HasDerivAt (fun r => u r z) (g z) s) (hg : HasDerivAt g v x) :
    HasDerivAt (fun r => V u r x) v s := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : ∀ᶠ z in 𝓝 (s,x), DifferentiableAt ℝ (uncurry u) z :=
    (h.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)
  have he : g =ᶠ[𝓝 x] fun z => fderiv ℝ (uncurry u) (s,z) (1,0) := by
    filter_upwards [ht,(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hv] with z hz h'
    exact hz.unique (dt h')
  have he' : (fun r => V u r x) =ᶠ[𝓝 s] fun r => fderiv ℝ (uncurry u) (r,x) (0,1) := by
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hv] with r hr
    exact (dx hr).deriv
  have hd₁ := hd.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x s).prodMk (hasDerivAt_id' x))
  have hd₂ := hd.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))
  have h₁ := hd₁.clm_apply (hasDerivAt_const x ((1:ℝ),(0:ℝ)))
  have h₂ := hd₂.clm_apply (hasDerivAt_const s ((0:ℝ),(1:ℝ)))
  simp only [map_zero,add_zero,comp_apply] at h₁ h₂
  rw [(hg.congr_of_eventuallyEq he.symm).unique h₁, h.isSymmSndFDerivAt (by simp) (0,1) (1,0)]
  exact h₂.congr_of_eventuallyEq he'

end DH5.Variation
end
