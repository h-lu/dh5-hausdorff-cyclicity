module

public import Solution.SevenSupply

/-! ### Consequences of the three-root examples, including both sharp lower bounds -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def Supply (R : ℝ) : Prop :=
  ∀ k > Real.pi, ∃ (a b τ c₁ : ℝ) (c : ℝ → ℝ),
    exampleParameters k a b τ ∧ b < c₁ ∧ c₁ < 1 ∧ analyticOne (exampleField a b τ c₁) ∧
    Tendsto c (𝓝[>] 0) (𝓝 1) ∧
    let Y := fun ε => exampleField a b τ (c ε) ε
    Tendsto Y (𝓝[>] 0) (𝓝 base) ∧ ¬ AnalyticAt ℝ Y 0 ∧
      ∀ η > 0, ∀ ρ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), b < c ε ∧ exampleBand R k ε η ρ (Y ε)

variable {R η ρ k ε : ℝ} {X : QuadField}

theorem exampleBand.pair (h : exampleBand R k ε η ρ X) : closePair X m₀ ρ := by
  simpa using h.2.2.2.2.1 0 (by rw [abs_zero]; exact (Real.exp_pos _).le)

theorem Supply.one (h : Supply R) : ∃ Y, analyticOne Y := by
  obtain ⟨a,b,τ,c,_,_,_,_,hh,_⟩ := h (Real.pi+1) (by linarith)
  exact ⟨_,hh⟩

theorem Supply.band (h : Supply R) (hk : Real.pi < k) (hη : 0 < η) (hρ : 0 < ρ) :
    ∃ ε > 0, ∃ X, exampleBand R k ε η ρ X := by
  obtain ⟨a,b,τ,c₁,c,_,_,_,_,_,_,_,hh⟩ := h k hk
  obtain ⟨e,he,_,hx⟩ := ((eventually_mem_nhdsWithin |>.and
    (hh η hη ρ hρ))).exists
  exact ⟨e,he,_,hx⟩

theorem Supply.pairs (h : Supply R) : PairSupply := by
  intro η hη ρ hρ
  obtain ⟨_,_,X,hx⟩ := h.band (k := Real.pi+1) (by linarith) hη hρ
  exact ⟨X,hx.1.1,hx.1.2,m₀,hx.2.1,hx.pair⟩

theorem Supply.lower (h : Supply R) : LowerLog R := by
  intro ξ hξ η hη
  obtain ⟨ε,hε,X,hx⟩ := h.band (k := Real.pi+ξ/2) (by linarith) hη one_pos
  obtain ⟨f,b,_,_,_,hw,hh,_⟩ := hx.2.2.2.2.2
  have hi := Real.exp_pos (-(Real.pi+ξ/2)/ε)
  have hu : Real.exp (-(Real.pi+ξ/2)/ε) ≤ b-f := by linarith
  have ht := hi.trans_le hu
  rw [← Real.le_log_iff_exp_le ht,div_le_iff₀ hε] at hu
  refine ⟨X,m₀,b-f,hx.1,hx.2.1,hx.pair.has,hw,?_⟩
  rw [hx.2.2.2.1]
  exact ⟨hε,ht,by linarith⟩

theorem Supply.seven (h : Supply R) : SevenParameters := by
  apply Seven.reduce h.pairs h.one
  intro δ hδ
  obtain ⟨_,_,X,hx⟩ := h.band (k := Real.pi+1) (by linarith) hδ one_pos
  obtain ⟨f,_,_,_,_,_,_,hn,hs,C,hc,hi,_⟩ := hx.2.2.2.2.2
  exact ⟨rotate X f,m₀,C,hn.2,hs.1,hc,hi⟩

theorem Supply.attain (h : Supply R) (hr : 0 < R) (hη : 0 < η) (hl : rotationLaw R η) :
    Attainment :=
  let hu := hl.sharp hη h.lower
  ⟨R,hr,η,hη,hl,hu.1,hu.2,h⟩

theorem Attainment.count (h : Attainment) : TheoremA := by
  obtain ⟨R,_,_,_,_,_,_,hs⟩ := h
  have hh : Supply R := hs
  exact sharp_count hh.pairs hh.one

theorem Attainment.law (h : Attainment) : TheoremB := by
  obtain ⟨R,hr,η,hη,hl,hu,hb,_⟩ := h
  exact ⟨R,hr,η,hη,hl,hu,hb⟩

theorem Attainment.seven (h : Attainment) : SevenParameters := by
  obtain ⟨R,_,_,_,_,_,_,hs⟩ := h
  exact Supply.seven (R := R) hs

end DH5
end
