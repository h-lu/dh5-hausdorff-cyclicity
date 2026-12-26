module

public import Solution.PathModel

/-! ### Both line defects are algebraic over the sampled germ -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {P : Model} {t : ℕ → ℝ} {r : ℝ*}

namespace Coeff
variable (h : Coeff t P)
include h

theorem eval (hr : r ∈ fieldOf t) :
    P.G r ∈ fieldOf t ∧ P.L r ∈ fieldOf t ∧ P.h r ∈ fieldOf t := by
  have h₂ : (2:ℝ*) ∈ fieldOf t := (fieldOf t).natCast_mem 2
  obtain ⟨he,ha,hb,hc,hd⟩ := h
  dsimp [Model.h,Model.L,Model.E,Model.D,Model.M,Model.G]
  refine ⟨?_,?_,?_⟩
  all_goals
    repeat' first
      | assumption
      | apply (fieldOf t).add_mem
      | apply (fieldOf t).sub_mem
      | apply (fieldOf t).mul_mem
      | apply (fieldOf t).div_mem
      | apply pow_mem
      | exact (fieldOf t).one_mem

theorem at_zero (hp : P.Close 0) (hr : P.L r = 0) : P.G r ∈ fieldOf t := by
  let F := fieldOf t
  let u := 1+2*P.c-P.d+P.e*P.b
  have hu : Lim u 1 := by
    simpa [u] using ((Lim.one.add (Lim.two.mul hp.c)).sub hp.d).add (hp.e.mul hp.b)
  have h₂ : (2:ℝ*) ∈ fieldOf t := F.natCast_mem 2
  have h₁ := F.one_mem
  have hb : u ∈ fieldOf t :=
    F.add_mem (F.sub_mem (F.add_mem h₁ (F.mul_mem h₂ h.c)) h.d) (F.mul_mem h.e h.b)
  have hm := cubic_mem (F.sub_mem (F.sub_mem h.b h₁) h.c) hb
    (F.add_mem (F.mul_mem h.e h.c) (F.mul_mem h₂ h.d)) (F.mul_mem h.e h.d) (x := r)
    (by
      unfold u
      unfold Model.L Model.E Model.D Model.M at hr
      linear_combination -hr) (nonzero_poly (hu.ne one_ne_zero) _ _ _)
  exact (h.eval hm).1

theorem at_one (hp : P.Close 1) (hr : P.G r = 0) : P.h r ∈ fieldOf t := by
  have hm := cubic_mem h.a h.b h.c h.d hr (nonzero_poly (hp.b.ne one_ne_zero) _ _ _)
  exact (h.eval hm).2.2
end Coeff

end DH5.Pathway
end
