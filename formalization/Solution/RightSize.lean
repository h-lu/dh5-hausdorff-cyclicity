module

public import Solution.Slant

/-! ### Bounds at the upper cut on the right -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane

variable {p : Params} {Γ : Orbit} {c M N : ℝ}

theorem within_of_pos (hc : marked (normalField p) 0 Γ) {z : Point} (hz : z ∈ Γ)
    (hv : 0 < dx p c z) : Within p c Γ (x p c z) := by
  obtain ⟨γ,T,hγ,_,hd,_,he,_⟩ := exists_isMinimalPeriodParam hc.1 _ hz
  have hx := (deriv_linear (c := c) (hd 0)).1
  rw [hγ] at hx
  obtain ⟨r,hr⟩ := (before_pos hx hv).exists
  obtain ⟨t,ht⟩ := (after_pos hx hv).exists
  rw [← hγ]
  exact ⟨⟨γ r,he ▸ mem_range_self _,hr⟩,γ t,he ▸ mem_range_self _,ht⟩

theorem ordered_size (gs : GSimple p c) (hc : marked (normalField p) 0 Γ)
    (hm : 0 < M) (hn : M ≤ N) (hv : 0 < dx p c (edge p c Γ (-M))) :
    size p c Γ 1 N ≤ size p c Γ 1 M := by
  have hp := support gs hc (Sky.hit gs hc (-M)) (Or.inl (Sky.hit gs hc (-N)))
  let u := edge p c Γ (-M)
  let v := edge p c Γ (-N)
  have hu : 0 < M*dy p c u-dx p c u := by
    unfold u edge
    rw [(Sky.velocity gs _ _).1,(Sky.velocity gs _ _).2]
    convert! mul_pos (Real.exp_pos (Sky.graph p c Γ (-M))) (Sky.speed gs (-M)
      (Sky.graph p c Γ (-M))) using 1
    ring
  have hh : M*(y p c v-y p c u) ≤ x p c v-x p c u := by
    unfold u v
    rw [(edge_eq gs _).1,(edge_eq gs _).1,(edge_eq gs _).2,(edge_eq gs _).2]
    linarith only [mul_le_mul_of_nonneg_right hn (Real.exp_pos (Sky.graph p c Γ (-N))).le]
  rw [size_eq gs (by norm_num : (1:ℝ)^2 = 1),size_eq gs (by norm_num),neg_one_mul,
    neg_one_mul,one_mul,one_mul]
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ hu
  change dy p c u*(x p c v-x p c u) ≤ dx p c u*(y p c v-y p c u) at hp
  change 0 < dx p c u at hv
  change _ * (x p c v-x p c u) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hp hm.le,mul_le_mul_of_nonneg_left hh hv.le]

namespace Along
variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r : ℕ → ℝ} (e : Along P Ω r)
include e

theorem right_pos (hm : 4 ≤ M) :
    ∃ δ > 0, ∀ᶠ i in atTop, δ ≤ size (P i) (r i) (Ω i) 1 M := by
  obtain ⟨δ,hδ,hz⟩ := e.zones hm
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hz,e.lim.height.eventually_lt_const hδ] with i hi hh
  rw [size,level,neg_one_mul,one_mul]
  linarith only [hi.initial,hh,hδ,mul_le_mul_of_nonneg_left hi.initial
    (show 0 ≤ M by linarith only [hm]),mul_le_mul_of_nonneg_right hm hδ.le]

theorem right_speed {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) (hm : 4 ≤ M)
    {R : ℝ} (hr : Tendsto (fun i => size (P i) (r i) (Ω i) 1 M) l (𝓝 R)) :
    0 < R ∧ ∀ᶠ i in l, 0 < dx (P i) (r i) (edge (P i) (r i) (Ω i) (-M)) := by
  obtain ⟨δ,hδ,hz⟩ := e.right_pos hm
  have hp := hδ.trans_le (ge_of_tendsto hr (hz.filter_mono hl))
  have hx : Tendsto (fun i => x (P i) (r i) (edge (P i) (r i) (Ω i) (-M))) l (𝓝 R) := by
    apply hr.congr'
    filter_upwards [e.simple.filter_mono hl] with i hi
    rw [size_eq hi (by norm_num : (1:ℝ)^2 = 1),neg_one_mul,one_mul]
  have hy : Tendsto (fun i => y (P i) (r i) (edge (P i) (r i) (Ω i) (-M))) l
      (𝓝 (1+R/M)) := by
    have hh := ((hx.add (e.lim.height.mono_left hl)).div_const M).const_add 1
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [e.simple.filter_mono hl] with i hi
    rw [(edge_eq hi _).1,(edge_eq hi _).2,neg_neg,sub_add_cancel,
      mul_div_cancel_left₀ _ (show M ≠ 0 by linarith only [hm])]
  have h₁ := (((e.lim.quad.mono_left hl).mul (hx.pow 2)).add
    ((e.lim.linear.mono_left hl).mul hx)).add (e.lim.const.mono_left hl)
  have h₂ := ((e.lim.normal.mono_left hl).add ((e.lim.cross.mono_left hl).mul hx)).add
    ((e.lim.pure.mono_left hl).mul hy)
  have hv := h₁.add (hy.mul h₂)
  have hM : 0 < M := by linarith only [hm]
  have h₃ : R/M ≤ R := div_le_self hp.le (by linarith only [hm])
  have h₄ : 0 < 1+2*R+ -1*(1+R/M) := by linarith only [hp,h₃]
  refine ⟨hp,?_⟩
  filter_upwards [e.simple.filter_mono hl,hv.eventually_const_lt (by positivity)] with i hi hj
  rw [dx_eq hi.2.2.2.2.ne' hi.1]
  exact hj

end Along

end DH5.Line
end
