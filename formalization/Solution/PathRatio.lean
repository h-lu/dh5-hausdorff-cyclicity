module

public import Solution.PathAxis

/-! ### Algebraicity of the ratios of the four inverse basis entries -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {X : Phys} {B : Axes} {w : ℝ*} {P : Model} {q : ℝ} {t : ℕ → ℝ}
    (e : Adapted X P B w q) (h : Defined t X) (hw : w ∈ fieldOf t)
include e h hw

theorem axis_mem : -B.k/B.l ∈ fieldOf t := by
  apply cubic_mem (a := (axis X w).a) (b := (axis X w).b)
    (c := (axis X w).c) (d := (axis X w).d)
  case hx => simpa only [Cub.ev,Cub.hom,one_pow,mul_one] using axis_root e
  case hy => exact nontrivial_cubic (axis_nonzero e)
  all_goals
    obtain ⟨ha,hb,hc,hd,hp,hq,hr,hs,ht,hu⟩ := h
    dsimp [axis]
    repeat' first
      | assumption
      | apply (fieldOf t).add_mem
      | apply (fieldOf t).sub_mem
      | apply (fieldOf t).mul_mem
      | apply (fieldOf t).neg_mem
      

theorem ratios : B.i/B.l ∈ fieldOf t ∧ B.j/B.l ∈ fieldOf t ∧ B.k/B.l ∈ fieldOf t := by
  have hl := e.axes.2.2.2.ne one_ne_zero
  have hn := e.time.ne one_ne_zero
  have hk : B.k/B.l ∈ fieldOf t := by
    simpa only [neg_div,neg_neg] using (fieldOf t).neg_mem (axis_mem e h hw)
  have h₁ := e.ty 1 0
  have h₂ := e.ty 0 1
  simp only [Axes.r,Axes.t,Phys.lin,Phys.aux,mul_one,mul_zero,zero_add,add_zero] at h₁ h₂
  have he : B.i/B.l = ((B.k/B.l)*X.a+X.c)/w-B.k/B.l := by
    field_simp
    linear_combination -h₁
  have hf : B.j/B.l = ((B.k/B.l)*X.b+X.d)/w-1 := by
    field_simp
    linear_combination -h₂
  let F := fieldOf t
  rw [he,hf]
  exact ⟨F.sub_mem (F.div_mem (F.add_mem (F.mul_mem hk h.a) h.c) hw) hk,
    F.sub_mem (F.div_mem (F.add_mem (F.mul_mem hk h.b) h.d) hw) F.one_mem,hk⟩

end DH5.Pathway
end
