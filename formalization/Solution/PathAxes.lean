module

public import Solution.PathRatio

/-! ### Recovering the absolute scale of the normalization from its mixed term -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {X : Phys} {B : Axes} {w : ℝ*} {P : Model} {q : ℝ} {t : ℕ → ℝ}
    (e : Adapted X P B w q) (h : Defined t X) (hw : w ∈ fieldOf t)
include e h hw

omit h hw in
theorem axis_scale : B.r (X.q+2*X.r*(-B.k/B.l)) (X.t+2*X.u*(-B.k/B.l)) = w*B.det := by
  have hl := e.axes.2.2.2.ne one_ne_zero
  let a := -B.k/B.l
  have hk : B.t 1 a = 0 := by unfold Axes.t a; field_simp; ring
  have h₁ := e.fx 1 (a+1)
  have h₂ := e.fx 1 a
  have h₃ := e.fx 0 1
  rw [show B.t 1 (a+1) = B.l by
    rw [show B.t 1 (a+1) = B.t 1 a+B.l by unfold Axes.t; ring,hk,zero_add]] at h₁
  rw [hk] at h₂
  have he : B.r 1 a*B.l = B.det := by unfold Axes.r Axes.det a; field_simp; ring
  change B.r (X.q+2*X.r*a) (X.t+2*X.u*a) = w*B.det
  dsimp [Phys.first,Phys.second,Model.F,Axes.r,Axes.t] at h₁ h₂ h₃ he ⊢
  linear_combination h₁-h₂-h₃+w*he

theorem axes_defined : B.i ∈ fieldOf t ∧ B.j ∈ fieldOf t ∧ B.k ∈ fieldOf t ∧ B.l ∈ fieldOf t := by
  obtain ⟨hi,hj,hk⟩ := ratios e h hw
  have hl := e.axes.2.2.2.ne one_ne_zero
  have ha := axis_mem e h hw
  have h₂ : (2:ℝ*) ∈ fieldOf t := (fieldOf t).natCast_mem 2
  have hn := e.time.ne one_ne_zero
  have hf : B.i/B.l-B.j/B.l*(B.k/B.l) = B.det/B.l^2 := by unfold Axes.det; field_simp
  have he : B.l =
      (B.i/B.l*(X.q+2*X.r*(-B.k/B.l))+B.j/B.l*(X.t+2*X.u*(-B.k/B.l))) /
        (w*(B.i/B.l-B.j/B.l*(B.k/B.l))) := by
    rw [hf,eq_div_iff (mul_ne_zero hn (div_ne_zero e.ne (pow_ne_zero _ hl)))]
    have hs := axis_scale e
    rw [Axes.r] at hs
    convert congrArg (fun x => x/B.l) hs.symm using 1
    · field_simp
    ring
  let F := fieldOf t
  have hu : B.l ∈ fieldOf t := by
    rw [he]
    exact F.div_mem (F.add_mem (F.mul_mem hi (F.add_mem h.q (F.mul_mem (F.mul_mem h₂ h.r) ha)))
      (F.mul_mem hj (F.add_mem h.t' (F.mul_mem (F.mul_mem h₂ h.u) ha))))
      (F.mul_mem hw (F.sub_mem hi (F.mul_mem hj hk)))
  have H {x : ℝ*} (h' : x/B.l ∈ fieldOf t) : x ∈ fieldOf t := by
    simpa only [div_mul_cancel₀ _ hl] using F.mul_mem h' hu
  exact ⟨H hi,H hj,H hk,hu⟩

end DH5.Pathway
end
