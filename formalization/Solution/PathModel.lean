module

public import Solution.PathAxes

/-! ### Algebraicity of all normalized quadratic coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

structure Coeff (t : ℕ → ℝ) (P : Model) : Prop where
  e : P.e ∈ fieldOf t
  a : P.a ∈ fieldOf t
  b : P.b ∈ fieldOf t
  c : P.c ∈ fieldOf t
  d : P.d ∈ fieldOf t

variable {X : Phys} {B : Axes} {w : ℝ*} {P : Model} {q : ℝ} {t : ℕ → ℝ}
    (e : Adapted X P B w q) (h : Defined t X) (hw : w ∈ fieldOf t)
include e h hw

omit e hw in
theorem Defined.quad {x y : ℝ*} (hx : x ∈ fieldOf t) (hy : y ∈ fieldOf t) :
    X.first x y ∈ fieldOf t ∧ X.second x y ∈ fieldOf t := by
  let F := fieldOf t
  have go {a b c : ℝ*} (ha : a ∈ fieldOf t) (hb : b ∈ fieldOf t) (hc : c ∈ fieldOf t) :
      a*x^2+b*x*y+c*y^2 ∈ fieldOf t :=
    F.add_mem (F.add_mem (F.mul_mem ha (pow_mem hx 2)) (F.mul_mem (F.mul_mem hb hx) hy))
      (F.mul_mem hc (pow_mem hy 2))
  exact ⟨go h.p h.q h.r,go h.s h.t' h.u⟩

theorem normalized_quad {x y : ℝ*} (hx : x ∈ fieldOf t) (hy : y ∈ fieldOf t) :
    P.F x y ∈ fieldOf t ∧ P.J x y ∈ fieldOf t := by
  let F := fieldOf t
  obtain ⟨hi,hj,hk,hl⟩ := axes_defined e h hw
  have hd : B.det ∈ fieldOf t := F.sub_mem (F.mul_mem hi hl) (F.mul_mem hj hk)
  let u := (B.l*x-B.j*y)/B.det
  let v := (B.i*y-B.k*x)/B.det
  have hu : u ∈ fieldOf t := F.div_mem (F.sub_mem (F.mul_mem hl hx) (F.mul_mem hj hy)) hd
  have hv : v ∈ fieldOf t := F.div_mem (F.sub_mem (F.mul_mem hi hy) (F.mul_mem hk hx)) hd
  have hm := e.ne
  have hr : B.r u v = x := by unfold Axes.r u v; field_simp; unfold Axes.det; ring
  have ht : B.t u v = y := by unfold Axes.t u v; field_simp; unfold Axes.det; ring
  obtain ⟨h₁,h₂⟩ := h.quad hu hv
  have ha := e.fx u v
  have hb := e.jy u v
  have hn := e.time.ne one_ne_zero
  rw [hr,ht] at ha hb
  rw [show P.F x y = _ from (eq_div_iff hn).2 ((mul_comm _ _).trans ha.symm),
      show P.J x y = _ from (eq_div_iff hn).2 ((mul_comm _ _).trans hb.symm)]
  exact ⟨F.div_mem (F.add_mem (F.mul_mem hi h₁) (F.mul_mem hj h₂)) hw,
    F.div_mem (F.add_mem (F.mul_mem hk h₁) (F.mul_mem hl h₂)) hw⟩

theorem coefficients (he : P.e ∈ fieldOf t) : Coeff t P := by
  let F := fieldOf t
  have ha := (normalized_quad e h hw F.one_mem F.zero_mem).2
  obtain ⟨hd,hc⟩ := normalized_quad e h hw F.zero_mem F.one_mem
  have hb := (normalized_quad e h hw F.one_mem F.one_mem).2
  simp only [Model.J,Model.F,mul_one,one_pow,mul_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero,zero_add,zero_sub] at ha hb hc hd
  have h₁ := F.sub_mem hc F.one_mem
  have h₂ := F.sub_mem (F.sub_mem hb hc) ha
  have h₃ := F.neg_mem hd
  simp only [add_sub_cancel_right,add_sub_cancel_left,neg_neg] at h₁ h₂ h₃
  exact ⟨he,ha,h₂,h₁,h₃⟩

end DH5.Pathway
end
