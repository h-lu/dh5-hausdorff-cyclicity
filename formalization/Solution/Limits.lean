module

public import Solution.Convergence

/-! ### Selection and compactness for simultaneous parameter and orbit estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DH5

variable {ι κ : Type*} {l : Filter ι}

theorem select_tail {P : ι → κ → Prop} [Nonempty κ] (h : ∀ᶠ i in l, ∃ k, P i k) :
    ∃ k : ι → κ, ∀ᶠ i in l, P i (k i) := by
  classical
  let k (i : ι) : κ := if h : ∃ k, P i k then h.choose else Classical.arbitrary κ
  exact ⟨k,h.mono fun i hi => by rw [show k i = hi.choose by simp [k,hi]]; exact hi.choose_spec⟩

theorem finite_limit {l : Ultrafilter ι} {f : ι → ℝ} {K : ℝ}
    (h : ∀ᶠ i in l, |f i| ≤ K) : ∃ x, Tendsto f l (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := -K) (b := K)).ultrafilter_le_nhds
    (Ultrafilter.map f l) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact h.mono fun _ hi => abs_le.mp hi)
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

theorem finite_limit_of_le {l : Ultrafilter ι} {f g : ι → ℝ} {x : ℝ}
    (hg : Tendsto g l (𝓝 x)) (h : ∀ᶠ i in l, |f i| ≤ g i) :
    ∃ y, Tendsto f l (𝓝 y) := by
  exact finite_limit ((h.and (hg.eventually_lt_const (lt_add_one x))).mono fun _ hi =>
    hi.1.trans hi.2.le)

theorem finite_or_infinite (l : Ultrafilter ι) (f : ι → ℝ) :
    (∃ x, Tendsto f l (𝓝 x)) ∨ Tendsto (fun i => |f i|) l atTop := by
  by_cases hb : ∃ K, ∀ᶠ i in l, |f i| ≤ K
  · exact Or.inl (finite_limit hb.choose_spec)
  right
  rw [tendsto_atTop]
  intro K
  exact (Ultrafilter.eventually_not.mpr (not_exists.mp hb K)).mono fun _ h => le_of_not_ge h

theorem bounded_tail {P : ι → κ → Prop} {F : ι → κ → ℝ}
    (h : ∀ u : Ultrafilter (ι × κ), Tendsto (Prod.fst : ι × κ → ι) u l →
      (∀ᶠ z : ι × κ in u, P z.1 z.2) → ¬ Tendsto (Function.uncurry F) u atTop) :
    ∃ K, ∀ᶠ i in l, ∀ k, P i k → F i k ≤ K := by
  by_contra hn
  let g := choices l P ⊓ comap (Function.uncurry F) atTop
  have hg : g.NeBot := by
    apply inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨w,hw,he⟩ := mem_comap.mp ht
    obtain ⟨K,hK⟩ := mem_atTop_sets.mp hw
    by_contra hem
    apply hn
    refine ⟨K,(choices_iff (Q := fun z : ι × κ => F z.1 z.2 ≤ K)).mp ?_⟩
    filter_upwards [hs] with z hz
    apply le_of_not_gt
    exact fun hgt => hem ⟨z,hz,he (hK _ hgt.le)⟩
  have hg₁ : ↑(Ultrafilter.of g) ≤ choices l P := (Ultrafilter.of_le g).trans inf_le_left
  exact h (Ultrafilter.of g) (choices_fst.mono_left hg₁) (choices_prop.filter_mono hg₁)
    (tendsto_iff_comap.mpr ((Ultrafilter.of_le g).trans inf_le_right))

theorem tendsto_sum_zero {f g : ι → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto (fun i => g i - f i) l (𝓝 0)) :
    Tendsto g l (𝓝 a) := by
  simpa using hg.add hf

theorem abs_bound_zero {f g : ι → ℝ} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ i in l, |g i| ≤ f i) : Tendsto g l (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero' (Eventually.of_forall
    fun _ => abs_nonneg _) h hf)

end DH5
end
