module

public import Solution.ScaledZero

/-! ### Choosing section parameters with several simultaneous requirements -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem growing_choice {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ i in atTop, P i n) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ i in atTop, P i (k i) := by
  classical
  let k := fun i : ℕ => Nat.findGreatest (P i) i
  refine ⟨k,tendsto_atTop.mpr (fun n => ?_),?_⟩
  · filter_upwards [h n,eventually_ge_atTop n] with i hi hn
    exact Nat.le_findGreatest hn hi
  exact (h 0).mono fun _ hi => Nat.findGreatest_spec (Nat.zero_le _) hi

theorem shrinking_choice {P : ℕ → ℝ → Prop} (h : ∀ ε > 0, ∀ᶠ i in atTop, P i ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop, 0 < e i ∧ P i (e i) := by
  have h₁ (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  obtain ⟨k,hk,hp⟩ := growing_choice (P := fun i n => P i (1/((n:ℝ)+1)))
    (fun n => h _ (h₁ n))
  exact ⟨fun i => 1/((k i:ℝ)+1),tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,
    hp.mono fun i hi => ⟨h₁ _,hi⟩⟩

theorem absolute_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h : ∀ ε > 0, ∀ᶠ i in l, |f i| ≤ ε) : Tendsto f l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h _ (half_pos he)] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi.trans_lt (half_lt_self he)

end DH5
end
