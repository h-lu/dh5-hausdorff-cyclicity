module

public import Solution.ChoiceCharts

/-! ### One fixed geometry and all rate margins for a prescribed exponent -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

open Law

def sectionSet (J : Cuts) (r j : ℝ) := if j = 1 then rightSet J r else leftSet

@[simp] theorem section_right (J : Cuts) (r : ℝ) : sectionSet J r 1 = rightSet J r := by
  simp [sectionSet]

@[simp] theorem section_left (J : Cuts) (r : ℝ) : sectionSet J r (-1) = leftSet := by
  norm_num [sectionSet]

structure Setup (k : ℝ) where
  L : Law
  J : Cuts
  κ : ℝ
  A : ℝ
  ω : ℝ
  ρ : ℝ
  V : ℝ
  σ : ℝ
  U : ℝ
  r : ℝ
  δ : ℝ → ℝ
  M : ℝ → ℝ
  K : ℝ → ℝ
  margin : Margin k L.b L.τ κ A ω
  small : L.h ≤ 1/64
  cut : Real.exp J.Z ≤ 1/8
  low : L.LowBox J κ ρ V
  roof : L.RoofBound σ U
  ramp : ∀ j, sense j → L.RampBox J j (δ j) (M j)
  open_range : 0 < r
  sections : ∀ᶠ q in 𝓝 center, (∀ j, sense j → L.SectionMap J q j (K j) (sectionSet J r j)) ∧
    (∀ x ∈ leftSet, |L.leg J q (-1) x-1| ≤ ρ/4)

theorem exists_setup {k : ℝ} (hk : Real.pi < k) : Nonempty (Setup k) := by
  obtain ⟨ω,hω,hk'⟩ := exists_between hk
  obtain ⟨κ,hκ,hh⟩ := exists_between ((lt_div_iff₀ Real.pi_pos).mpr
    (by simpa : 1*Real.pi < ω))
  obtain ⟨ρ,hρ,V,hv⟩ := low_bound hκ
  obtain ⟨b,τ,A,ha,hτ,hm⟩ := margins hρ hk hκ ((lt_div_iff₀ Real.pi_pos).mp hh) hk'
  let N := 1+16/ρ
  have hn : 1 < N := lt_add_of_pos_right _ (by positivity)
  have hn' := one_pos.trans hn
  have hu : 2/N < ρ/4 := by rw [div_lt_iff₀ hn']; unfold N; field_simp; linarith
  obtain ⟨h,Z,δ,M,hs,hZ,hr⟩ := choose_charts
    ⟨hm.params.2.1,hm.upper⟩ ⟨hm.params.2.2.2.1,hm.params.2.2.2.2.1⟩ N
  let L : Law := ⟨b,τ,h⟩
  let J : Cuts := ⟨Z,N⟩
  obtain ⟨σ,U,ht⟩ := (hr 1 (.inl rfl)).basic.roof
  obtain ⟨B,hB,r,hp,h₁⟩ := right_section (J := J) L hZ hn
  obtain ⟨C,hC,h₂⟩ := left_section (J := J) L hZ hn hu
  refine ⟨L,J,κ,A,ω,ρ,V,σ,U,r,δ,M,both B C,hm,hs,hZ,
    ⟨hv L ha hτ,hn',?_⟩,ht,hr,hp,?_⟩
  · change 1/N ≤ _
    linarith only [hu,show 2/N = 2*(1/N) by ring]
  filter_upwards [h₁,h₂] with q hi hj
  refine ⟨fun j h => ?_,fun x hx => (hj x hx).2⟩
  rcases h with rfl|rfl
  · rw [both_right,section_right]
    exact ⟨.inl rfl,hB,ordConnected_Icc,hi⟩
  rw [both_left,section_left]
  exact ⟨.inr rfl,hC,ordConnected_Icc,fun _ h => (hj _ h).1⟩

end DH5.Three
end
