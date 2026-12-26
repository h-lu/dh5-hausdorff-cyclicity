module

public import Solution.OutJet

/-! ### The transverse flux of the upper cut in the limit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

theorem identities (ω t : ℝ) :
    1+m t-m t^2*slant ω 0 t = m t*(2-ω) ∧
    m t*(l t*slant ω 0 t+slope ω 0 t) = ω := by
  have := vp t
  unfold slant slope l m
  constructor <;> field_simp <;> ring

theorem slant_cancel {ω t : ℝ} (ho : 0 < ω) (hl : ω ≤ tiny) :
    let w := slant ω 0 t
    0 < (1+m t)*w+ -m t^2*w^2 ∧
    m t*(w/((1+m t)*w+ -m t^2*w^2)-l t*w-slope ω 0 t) = 1/(2-ω)-ω := by
  intro w
  have hv : 0 < w := by have := vp t; unfold w slant; positivity
  have he : 0 < 2-ω := by unfold tiny at hl; linarith only [hl]
  have hh : (1+m t)*w+ -m t^2*w^2 = m t*(2-ω)*w := by
    linear_combination w*(identities ω t).1
  have hm := mp t
  rw [hh]
  refine ⟨by positivity,?_⟩
  have ha : m t*(w/(m t*(2-ω)*w)) = 1/(2-ω) := by field_simp
  linarith only [ha,show m t*(l t*w+slope ω 0 t) = ω from (identities ω t).2]

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}

namespace Port
variable (e : Port l P r Ω M R)
include e

theorem shrink : Tendsto (fun i => v (finish P r Ω M i)) l (𝓝 (v (Real.log R))) :=
  e.loc.neg.rexp

theorem mlim : Tendsto (fun i => m (finish P r Ω M i)) l (𝓝 (m (Real.log R))) :=
  (e.shrink.const_add 1).inv₀ (add_pos one_pos (vp _)).ne'

theorem edge_limit :
    Tendsto (fun i => slant M⁻¹ (h (P i) (r i)) (finish P r Ω M i)) l
      (𝓝 (slant M⁻¹ 0 (Real.log R))) ∧
    Tendsto (fun i => slope M⁻¹ (h (P i) (r i)) (finish P r Ω M i)) l
      (𝓝 (slope M⁻¹ 0 (Real.log R))) ∧
    Tendsto (fun i => accel M⁻¹ (h (P i) (r i)) (finish P r Ω M i)) l
      (𝓝 (accel M⁻¹ 0 (Real.log R))) := by
  have hh := ((e.seq.lim.height.mono_left e.le).const_mul M⁻¹).const_add 1
  have hv := e.shrink
  exact ⟨((hh.mul hv).const_add M⁻¹).mul (hv.const_add 1),
    hv.neg.mul ((hh.mul ((hv.const_mul 2).const_add 1)).const_add M⁻¹),
    hv.mul ((hh.mul ((hv.const_mul 4).const_add 1)).const_add M⁻¹)⟩

theorem jump_limit :
    Tendsto (fun i => m (finish P r Ω M i)*jump (P i) (r i) M⁻¹ (finish P r Ω M i)) l
      (𝓝 (1/(2-M⁻¹)-M⁻¹)) := by
  have hz := e.seq.lim
  have hv := e.shrink
  have hm := e.mlim
  have h₁ := ((hz.quad.mono_left e.le).add (((hz.linear.mono_left e.le).const_mul 1).mul hv)).add
    ((hz.const.mono_left e.le).mul (hv.pow 2))
  have h₂ := (hz.normal.mono_left e.le).add
    ((((hz.cross.mono_left e.le).const_mul 1).sub (hz.normal.mono_left e.le)).mul hm)
  have h₃ := (hz.pure.mono_left e.le).mul (hm.pow 2)
  have hh := ((((hz.height.mono_left e.le).const_mul (-1)).mul (hv.pow 2)).mul (hv.const_add 1))
  rw [mul_zero,zero_mul,zero_mul,zero_add,zero_add] at h₁
  rw [one_mul,show (2:ℝ)-1 = 1 by norm_num,one_mul] at h₂
  rw [neg_one_mul] at h₃
  rw [mul_zero,zero_mul,zero_mul] at hh
  obtain ⟨hw,hd,_⟩ := e.edge_limit
  have hu := (h₁.add (h₂.mul hw)).add (h₃.mul (hw.pow 2))
  rw [zero_add] at hu
  have hq := slant_cancel (t := Real.log R) e.α e.narrow
  have he := hm.mul ((((hw.sub hh).div hu hq.1.ne').sub ((hm.const_sub 2).mul hw)).sub hd)
  rw [sub_zero] at he
  rw [← hq.2]
  exact he

end Port

end DH5.Line.Outward
end
