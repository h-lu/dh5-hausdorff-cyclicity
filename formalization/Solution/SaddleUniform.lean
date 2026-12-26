module

public import Solution.SaddleCross

/-! ### A uniform lower estimate for the two weighted speed derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

theorem uniform_positive {l : Filter ℕ} {x y : ℝ} {P : ℕ → ℝ → Prop} {f : ℕ → ℝ → ℝ}
    (h : ∀ (u : Ultrafilter (ℕ × ℝ)) (r : ℝ), r ∈ Icc x y →
      Tendsto (@Prod.fst ℕ ℝ) u l → Tendsto (@Prod.snd ℕ ℝ) u (𝓝 r) →
      (∀ᶠ j : ℕ × ℝ in u, j.2 ∈ Icc x y ∧ P j.1 j.2) →
      ∃ a > 0, Tendsto (uncurry f) u (𝓝 a)) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ t ∈ Icc x y, P i t → δ ≤ f i t := by
  have hh : ∀ᶠ i in l, ∀ t ∈ Icc x y, P i t → 0 < f i t := by
    apply along_choices
    intro u hn ha
    obtain ⟨r,hr,ht⟩ := section_limit (t := @Prod.snd ℕ ℝ) ha
    by_cases hp : ∀ᶠ j : ℕ × ℝ in u, P j.1 j.2
    · obtain ⟨a,ha,he⟩ := h u r hr hn ht (ha.and hp)
      exact (he.eventually_const_lt ha).mono fun _ h₁ _ => h₁
    exact (Ultrafilter.eventually_not.mpr hp).mono fun _ h₁ h₂ => (h₁ h₂).elim
  obtain ⟨K,hK⟩ := bounded_tail (l := l) (F := fun i t => (f i t)⁻¹)
    (P := fun i t => t ∈ Icc x y ∧ P i t) (fun u hn hu => by
      obtain ⟨r,hr,ht⟩ := section_limit (t := @Prod.snd ℕ ℝ) (hu.mono fun _ h₁ => h₁.1)
      obtain ⟨a,ha,he⟩ := h u r hr hn ht hu
      exact not_tendsto_atTop_of_tendsto_nhds (he.inv₀ ha.ne'))
  refine ⟨(max K 1)⁻¹,inv_pos.mpr (lt_max_of_lt_right one_pos),?_⟩
  filter_upwards [hK,hh] with i hi hj
  intro t ht hp
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (hj _ ht hp))
    ((hi _ ⟨ht,hp⟩).trans (le_max_left K 1))

namespace Crossing
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c r : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H x y : ℝ} {z g : ℝ → ℝ} (e : Crossing l p c Γ b a H z g x y r)
include e

theorem guard {σ : ℝ} (hs : σ^2 = 1) :
    ∃ δ > 0, ∀ᶠ i in l, ∀ t ∈ Icc x y, 0 ≤ σ*(t-r i) →
      δ ≤ side (cfg p c i) (curve p c Γ i) t σ := by
  apply uniform_positive
  intro U t _ hn hT hP
  have hl := hn.mono_right e.le
  obtain ⟨q,hq⟩ := e.seq.slope_limit hl hT
  have hv := e.speed hn hT
  have h₁ := ((e.divg hn hT).sub hT).add ((e.vertical hn hT).mul hq)
  have h₂ := (e.Z hn hT).add ((hT.sub h₁).mul hq)
  have he := ((h₁.const_mul σ).add hv).add h₂
  simp only [show t-b-t+1*q = q-b by ring] at he h₁ h₂
  have ha : ∀ᶠ j : ℕ × ℝ in U, j.2 ∈ Icc x y := hP.mono fun _ hi => hi.1
  have hb : ∀ᶠ j : ℕ × ℝ in U, Arc (cfg p c j.1) (curve p c Γ j.1) x y :=
    (hn.eventually (e.extent x y)).mono fun _ h => arc e.span h
  have hc : 0 ≤ σ*(q-b) := by
    apply ge_of_tendsto ((hq.sub_const b).const_mul σ)
    filter_upwards [hP.mono (fun _ hi => hi.2),ha,hb,hn.eventually e.hit] with j hi hj hk hh
    change 0 ≤ σ*(grad p c Γ j.1 j.2-b)
    rw [← hh.2]
    rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] at hi ⊢
    · simpa only [one_mul,sub_nonneg] using! hk.mono hh.1 hj
        (by simpa only [one_mul,sub_nonneg] using hi)
    simpa only [neg_one_mul,neg_sub,sub_nonneg] using! hk.mono hj hh.1
      (by simpa only [neg_one_mul,neg_sub,sub_nonneg] using hi)
  have hd : 0 ≤ z t+(t-(q-b))*q := by
    apply ge_of_tendsto h₂
    filter_upwards [ha,hb] with j hi hj
    have hu := hj.turn_nonneg hi
    simpa only [turn,vp,u,d,Dv,add_sub_cancel_right,comp_apply] using! hu
  refine ⟨σ*(q-b)+(a-b*t+z t)+(z t+(t-(q-b))*q),?_,?_⟩
  · exact show 0 < σ*(q-b)+(a-b*t+z t)+(z t+(t-(q-b))*q) from by
      rcases hc.eq_or_lt with h|h
      · rcases (e.drift t).eq_or_lt with h'|h'
        · have hs' := left_ne_zero_of_mul (show σ*σ ≠ 0 by rw [← sq,hs]; norm_num)
          have hh := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hs')
          have hm := e.shape.saddle_stop e.saddle h'.symm
          rw [← h,← h',hm.2,hh,sub_self,sub_zero,zero_add,zero_add,zero_add]
          exact mul_pos (hm.1.symm ▸ div_pos e.saddle.2.1 e.saddle.1) e.saddle.1
        exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hc h') hd
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h (e.drift t)) hd
  simpa only [side,vp,turn,d,Dv,u,add_sub_cancel_right,comp_apply,uncurry] using! he

end Crossing

end DH5.Line.Core
end
