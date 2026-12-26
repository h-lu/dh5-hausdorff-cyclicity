module

public import Solution.OutGraph

/-! ### Finite right endpoints and the overlap with the scaled core -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

variable {p : Params} {c M R t : ℝ} {Γ : Orbit}

theorem overlap (ht : 0 < t) (ha : Core.At p c Γ t) :
    At p c Γ (Real.log (unit p c*t)) ∧
      graph p c Γ (Real.log (unit p c*t)) = Core.graph p c Γ t*(1+unit p c*t)/t^2 := by
  have hp := ha.scale.pos
  have hh := Real.exp_log (mul_pos hp ht)
  refine ⟨⟨ha.scale.root,ha.mark,by rw [hh]; exact ha.span⟩,?_⟩
  rw [graph,ρ_eq,hh,Core.graph]
  field_simp

theorem at_end (gs : GSimple p c) (hc : marked (normalField p) 0 Γ) (hm : 0 < M)
    (hp : 0 < size p c Γ 1 M) (hv : 0 < dx p c (across p c Γ M)) :
    At p c Γ (place p c Γ 1 M) ∧
      graph p c Γ (place p c Γ 1 M) = slant M⁻¹ (h p c) (place p c Γ 1 M) := by
  have hz : across p c Γ M ∈ Γ := Sky.hit gs hc _
  have hh : x p c (across p c Γ M) = Real.exp (place p c Γ 1 M) := by
    rw [place,Real.exp_log hp,size_eq gs (by norm_num : (1:ℝ)^2 = 1),neg_one_mul,one_mul]
    rfl
  have he := within_of_pos hc hz hv
  have hu := bottom_eq gs hc hz hv
  rw [hh] at he hu
  refine ⟨⟨gs,hc,he⟩,?_⟩
  have h₁ := place_eq (by norm_num : (1:ℝ)^2 = 1) hm hp
  rw [neg_one_mul,cut,one_mul] at h₁
  rw [graph,hu,across,← h₁,(coordinates gs _ _ _).2,mul_div_cancel_left₀ _ (ρp _).ne']

structure Port (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (M R : ℝ) : Prop where
  seq : Along p Γ c
  le : ↑l ≤ (atTop : Filter ℕ)
  large : 1000000 ≤ M
  pos : 0 < R
  limit : Tendsto (fun i => size (p i) (c i) (Γ i) 1 M) l (𝓝 R)
  high : 100*(1+R) ≤ M

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r : ℕ → ℝ} {l : Ultrafilter ℕ}

theorem ports (e : Along P Ω r) (hl : ↑l ≤ (atTop : Filter ℕ)) (hM : 1000000 ≤ M)
    (hr : Tendsto (fun i => size (P i) (r i) (Ω i) 1 M) l (𝓝 R)) (A : ℝ) :
    ∃ N S, A ≤ N ∧ Port l P r Ω N S := by
  have hm : 4 ≤ M := by linarith only [hM]
  obtain ⟨_,hv⟩ := e.right_speed hl hm hr
  let N := max (max A M) (100*(1+R))
  have ha : A ≤ N := le_max_of_le_left (le_max_left _ _)
  have hn : M ≤ N := le_max_of_le_left (le_max_right _ _)
  obtain ⟨δ,hδ,hh⟩ := e.right_pos (hm.trans hn)
  have he : ∀ᶠ i in l, |size (P i) (r i) (Ω i) 1 N| ≤ size (P i) (r i) (Ω i) 1 M := by
    filter_upwards [hh.filter_mono hl,hv,e.simple.filter_mono hl] with i hi hj hk
    rw [abs_of_pos (hδ.trans_le hi)]
    exact ordered_size hk (e.seq.orbit i) (by linarith only [hm]) hn hj
  obtain ⟨S,hS⟩ := finite_limit_of_le hr he
  have hs := le_of_tendsto_of_tendsto hS.abs hr he
  refine ⟨N,S,ha,e,hl,hM.trans hn,(e.right_speed hl (hm.trans hn) hS).1,hS,?_⟩
  apply le_trans _ (le_max_right (max A M) _)
  linarith only [(le_abs_self S).trans hs]

abbrev finish (P : ℕ → Params) (r : ℕ → ℝ) (Ω : ℕ → Orbit) (M : ℝ) (i : ℕ) :=
  place (P i) (r i) (Ω i) 1 M
abbrev curve (P : ℕ → Params) (r : ℕ → ℝ) (Ω : ℕ → Orbit) (i : ℕ) :=
  graph (P i) (r i) (Ω i)

namespace Port
variable (e : Port l P r Ω M R)
include e
theorem big : 4 ≤ M := by linarith only [e.large]
theorem Mpos : 0 < M := by linarith only [e.large]
theorem α : 0 < M⁻¹ := inv_pos.mpr e.Mpos
theorem loc : Tendsto (finish P r Ω M) l (𝓝 (Real.log R)) := e.limit.log e.pos.ne'
theorem endpt :
    ∀ᶠ i in l, At (P i) (r i) (Ω i) (finish P r Ω M i) ∧
      curve P r Ω i (finish P r Ω M i) =
        slant M⁻¹ (h (P i) (r i)) (finish P r Ω M i) := by
  filter_upwards [e.seq.simple.filter_mono e.le,e.limit.eventually_const_lt e.pos,
    (e.seq.right_speed e.le e.big e.limit).2] with i hi hh hv
  exact at_end hi (e.seq.seq.orbit i) e.Mpos hh hv

theorem over (t : ℝ) :
    ∀ᶠ i in l, unit (P i) (r i)*t < Real.exp (finish P r Ω M i) := by
  have hz := (e.seq.shrink.mono_left e.le).mul_const t
  rw [zero_mul] at hz
  exact hz.eventually_lt e.loc.rexp (Real.exp_pos _)

end Port

end DH5.Line.Outward
end
