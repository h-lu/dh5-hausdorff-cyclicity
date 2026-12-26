module

public import Solution.SevenMap

/-! ### Analytic dependence of the translation, matrix, clock and reduced field -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Seven

open scoped ContDiff

@[simp] theorem weight_base : weight base 0 = 1 := by
  rw [weight,lin,pivot_base]
  norm_num [base,QuadField.fderivCLM_apply]
@[simp] theorem factor_base : factor base 0 = 1 := by
  rw [factor,weight_base,shear_base]; simp [base]

def subfield (X : QuadField) (b : ℝ) :=
  coeff X (pivot X b) (shear X b) (factor X b) (weight X b)

theorem slice (X : QuadField) (b : ℝ) : seven (subfield X b) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

@[simp] theorem subfield_base : subfield base 0 = base := by
  rw [subfield,pivot_base,shear_base,factor_base,weight_base]
  ext <;> norm_num [base,coeff,QuadField.eval,QuadField.fderivCLM_apply]

variable {b : QuadField → ℝ}

theorem coeff_analytic {p : QuadField → Point} {s d w : QuadField → ℝ}
    (hp : AnalyticAt ℝ p base) (hs : AnalyticAt ℝ s base)
    (hd : AnalyticAt ℝ d base) (hw : AnalyticAt ℝ w base) (hn : d base ≠ 0) :
    AnalyticAt ℝ (fun X => coeff X (p X) (s X) (d X) (w X)) base := by
  have hx : AnalyticAt ℝ (fun X => X) base := analyticAt_id
  have hu : AnalyticAt ℝ (fun X : QuadField => X.eval (p X)) base :=
    (QuadField.contDiff_eval ω).contDiffAt.analyticAt.comp (aprod hx hp)
  have hh := Pathway.analytic_linear hx hp (1,0)
  have k (n : Fin 12) := analytic_coef n base
  have ht : AnalyticAt ℝ (fun _ : QuadField => (2:ℝ)) base := analyticAt_const
  have q (i j : Fin 12) := (k i).add (hs.mul (k j))
  have t := ht.mul hs
  apply analytic_field
  intro i
  fin_cases i
  · exact hw.mul (analyticAt_fst.comp hu)
  · exact hw.mul hh.1
  · exact analyticAt_const (v := (0:ℝ))
  · exact hw.mul (((k 3).sub (hs.mul (k 4))).add ((hs.pow 2).mul (k 5)))
  · exact (hw.mul ((k 4).sub (t.mul (k 5)))).div hd hn
  · exact (hw.mul (k 5)).div (hd.pow 2) (pow_ne_zero _ hn)
  · exact analyticAt_const (v := (0:ℝ))
  · exact analyticAt_const (v := (0:ℝ))
  · exact analyticAt_const (v := (-1:ℝ))
  · exact (hw.mul hd).mul (((q 9 3).sub (hs.mul (q 10 4))).add ((hs.pow 2).mul (q 11 5)))
  · exact hw.mul ((q 10 4).sub (t.mul (q 11 5)))
  exact analyticAt_const (v := (1:ℝ))

theorem matrix_analytic {s d : QuadField → ℝ}
    (hs : AnalyticAt ℝ s base) (hd : AnalyticAt ℝ d base) :
    AnalyticAt ℝ (fun X => matrix (s X) (d X)) base := by
  have ha : AnalyticAt ℝ (fun _ : QuadField => (1:ℝ)) base := analyticAt_const
  have hc (L : Point →L[ℝ] Point) : AnalyticAt ℝ (fun _ : QuadField => L) base := analyticAt_const
  exact ((hc _).add ((hd.sub ha).smul (hc _))).add ((hd.mul hs).smul (hc _))

theorem scale_analytic (h : AnalyticAt ℝ b base) (hb : b base = 0) :
    AnalyticAt ℝ (fun X => weight X (b X)) base ∧
    AnalyticAt ℝ (fun X => factor X (b X)) base := by
  have hx : AnalyticAt ℝ (fun X => X) base := analyticAt_id
  have hp := pivot_analytic hx h rfl
  have hs := (analytic_data hx h rfl hb).2.1
  have hh : AnalyticAt ℝ (fun X => weight X (b X)) base := by
    have he : (lin base (b base) (0,1)).2 ≠ 0 := by
      rw [hb,lin,pivot_base]
      norm_num [base,QuadField.fderivCLM_apply]
    exact ((Pathway.analytic_linear hx hp (0,1)).2.inv he).neg
  exact ⟨hh,hh.mul ((analytic_coef 11 base).add (hs.mul (analytic_coef 5 base)))⟩

end DH5.Seven
end
