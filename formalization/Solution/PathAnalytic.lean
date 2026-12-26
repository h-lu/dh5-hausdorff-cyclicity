module

public import Solution.PathDefects

/-! ### Analytic functions before normalization and the vanishing spectral discriminant -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {ι : Type*} [NormedAddCommGroup ι] [NormedSpace ℝ ι] {a : ι}
    {X : ι → QuadField} {m : ι → Point}

theorem analytic_linear (h : AnalyticAt ℝ X a) (k : AnalyticAt ℝ m a) (z : Point) :
    AnalyticAt ℝ (fun i => ((X i).fderivCLM (m i) z).1) a ∧
    AnalyticAt ℝ (fun i => ((X i).fderivCLM (m i) z).2) a := by
  have hu := ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp k
  have hv := ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp k
  have hh (i : Fin 12) := (analytic_coef i (X a)).comp h
  have hx : AnalyticAt ℝ (fun _ : ι => z.1) a := analyticAt_const
  have hy : AnalyticAt ℝ (fun _ : ι => z.2) a := analyticAt_const
  have h₂ : AnalyticAt ℝ (fun _ : ι => (2:ℝ)) a := analyticAt_const
  have go (i j r s t : Fin 12) :=
    ((((hh i).add ((h₂.mul (hh r)).mul hu)).add ((hh s).mul hv)).mul hx).add
      ((((hh j).add ((hh s).mul hu)).add ((h₂.mul (hh t)).mul hv)).mul hy)
  exact ⟨go 1 2 3 4 5,go 7 8 9 10 11⟩

theorem analytic_trace (h : AnalyticAt ℝ X a) (k : AnalyticAt ℝ m a) :
    AnalyticAt ℝ (fun i => tr (X i) (m i)) a := by
  simp_rw [tr_eq]
  exact (analytic_linear h k (1,0)).1.add (analytic_linear h k (0,1)).2

theorem analytic_jac (h : AnalyticAt ℝ X a) (k : AnalyticAt ℝ m a) :
    AnalyticAt ℝ (fun i => jac (X i) (m i)) a := by
  simp_rw [jac_eq]
  obtain ⟨ha,hb⟩ := analytic_linear h k (1,0)
  obtain ⟨hc,hd⟩ := analytic_linear h k (0,1)
  exact (ha.mul hd).sub (hb.mul hc)

def square (X : QuadField) (m : Point) := (4*jac X m-(tr X m)^2)/(tr X m)^2

theorem square_spec {Y : QuadField} {y : Point} {ε : ℝ}
    (h : spectrum Y y (tr Y y/2) ε) : square Y y = ε^2 := by
  have ht := (div_ne_zero_iff.mp h.2.1).1
  rw [square,h.2.2.2.2]; field_simp; ring

theorem square_analytic (h : AnalyticAt ℝ X a) (k : AnalyticAt ℝ m a)
    (ht : tr (X a) (m a) ≠ 0) : AnalyticAt ℝ (fun i => square (X i) (m i)) a := by
  have h₂ := (analytic_trace h k).pow 2
  have h₄ : AnalyticAt ℝ (fun _ : ι => (4:ℝ)) a := analyticAt_const
  exact ((h₄.mul (analytic_jac h k)).sub h₂).div h₂ (pow_ne_zero 2 ht)

theorem physical {Y : ℝ → QuadField} {M : ℝ → Point} (t : ℕ → ℝ)
    (h : AnalyticAt ℝ Y 0) (k : AnalyticAt ℝ M 0) :
    Defined t (phys (Y ∘ t) (M ∘ t)) ∧ rate (Y ∘ t) (M ∘ t) ∈ fieldOf t := by
  have hh (i : Fin 12) := analytic (t := t) ((analytic_coef i _).comp h)
  obtain ⟨ha,hc⟩ := analytic_linear h k (1,0)
  obtain ⟨hb,hd⟩ := analytic_linear h k (0,1)
  have h₂ : AnalyticAt ℝ (fun _ : ℝ => (2:ℝ)) 0 := analyticAt_const
  exact ⟨⟨analytic ha,analytic hb,analytic hc,analytic hd,hh 3,hh 4,hh 5,hh 9,hh 10,hh 11⟩,
    analytic ((analytic_trace h k).div h₂ (by norm_num))⟩

end DH5.Pathway
end
