module

public import Solution.PathTests

/-! ### Taking normalized subsequences for arbitrary marked periodic images -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {X : ℕ → QuadField} {m : ℕ → Point} {C Γ : ℕ → Orbit} {p : ℕ → Params}
    {B : ℕ → Basis2} {q : ℝ}

theorem take_limit (h : ∀ n, Trial (X n) (m n) (C n) (p n) (B n)) :
    ∃ (φ : ℕ → ℕ) (q : ℝ), Tendsto φ atTop atTop ∧
      Tendsto (fun i => (p (φ i)).a₁) atTop (𝓝 q) := by
  have hb (n : ℕ) : (p n).a₁ ∈ Icc (-10:ℝ) 10 := abs_le.mp (h n).bounds.2.1
  obtain ⟨q,_,φ,hφ,hq⟩ := isCompact_Icc.tendsto_subseq hb
  exact ⟨φ,q,hφ.tendsto_atTop,hq⟩

theorem normalized_seq (hx : Tendsto X atTop (𝓝 base)) (hm : Tendsto m atTop (𝓝 m₀))
    (h : ∀ n, Trial (X n) (m n) (C n) (p n) (B n))
    (hq : Tendsto (fun i => (p i).a₁) atTop (𝓝 q)) :
    Sequence p (fun i => pull (m i) (B i) (C i)) q ∧
      Line.High p (fun i => pull (m i) (B i) (C i)) := by
  have hp : normalized p := ⟨fun n => (h n).spec.2.2.1,
    (ratio_tends hx hm).congr (fun n => ratio_eq (h n).spec),
    10,by norm_num,Eventually.of_forall fun n => (h n).bounds⟩
  exact ⟨⟨hp,fun i => (h i).mark,hq⟩,fun i => (h i).mult ▸ (h i).high⟩

theorem analytic_exclude {Y : ℝ → QuadField} {M : ℝ → Point} {t : ℕ → ℝ}
    (hy : AnalyticAt ℝ Y 0) (hy₀ : Y 0 = base) (hm : AnalyticAt ℝ M 0) (hm₀ : M 0 = m₀)
    (ht : Tendsto t atTop (𝓝[≠] 0))
    (h : ∀ n, Trial (Y (t n)) (M (t n)) (C n) (p n) (B n))
    (hq : Tendsto (fun i => (p i).a₁) atTop (𝓝 q)) : False := by
  have h₀ := (tendsto_nhdsWithin_iff.mp ht).1
  have hx := hy.continuousAt.tendsto.comp h₀
  have hz := hm.continuousAt.tendsto.comp h₀
  rw [hy₀] at hx
  rw [hm₀] at hz
  obtain ⟨ho,hh⟩ := normalized_seq hx hz h hq
  have ha : Adapted (phys (Y ∘ t) (M ∘ t)) (model p) (axes B) (rate (Y ∘ t) (M ∘ t)) q :=
    ⟨lift_frame (C := C) (fun i => (h i).toReduction),phys_lim hx hz,
      model_close ho (ho.endpoint hh),rate_lim hx hz⟩
  obtain ⟨hX,hw⟩ := physical t hy hm
  have hf := square_analytic hy hm (by norm_num [hy₀,hm₀])
  have he (n : ℕ) := square_spec (h n).spec
  have he' : (model p).e ∈ fieldOf t := by
    rw [show (model p).e = seq ((fun i => square (Y i) (M i)) ∘ t) from
      seq_eq (Eventually.of_forall fun n => (he n).symm)]
    exact analytic hf
  exact impossible ho hh ht (coefficients ha hX hw he')
    (slow ht hf (by norm_num [square,hy₀,hm₀]) he ho.norm.1)

end DH5.Pathway
end
