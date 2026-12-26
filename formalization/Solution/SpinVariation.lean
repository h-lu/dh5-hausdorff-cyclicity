module

public import Solution.SpinField

/-! ### Positive signed area swept by the infinitesimal rotation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem up_on_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ha : f a = 0) (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ (f t = 0 → 0 < d)) :
    0 < f b := by
  have hc : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hn (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ f s := by
    by_contra! hh
    apply no_down (hc.mono (Icc_subset_Icc_right hs.2)) hs.1 ha.ge hh
    intro t ht he
    obtain ⟨_,hh,hp⟩ := hd t ⟨ht.1,ht.2.le.trans hs.2⟩
    exact (after_pos hh (hp he)).mono fun _ h => he.ge.trans h.le
  have hb := right_mem_Icc.mpr hab.le
  apply (hn b hb).lt_of_ne
  intro he
  obtain ⟨_,hh,hp⟩ := hd b hb
  obtain ⟨x,hx,hy⟩ := ((before_pos hh (hp he.symm)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hab))).exists
  exact (hn x (Ioo_subset_Icc_self hy)).not_gt (hx.trans_eq he.symm)

open Variation
variable {X : QuadField} {p : Point} {σ β T : ℝ} {u : ℝ → ℝ → Point}

theorem spin_variation (hs : sense σ) (hT : 0 < T)
    (hz : ∀ᶠ z in 𝓝 β, u 0 z = p)
    (hc : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 2 (uncurry u) (t,β))
    (hd : ∀ᶠ z in 𝓝 β, ∀ t ∈ Icc 0 T,
      HasDerivAt (fun r => u r z) ((spin X σ z).eval (u t z)) t)
    (hn : ∀ t ∈ Icc 0 T, (spin X σ β).eval (u t β) ≠ 0) :
    0 < σ * det2 ((spin X σ β).eval (u T β)) (V u T β) := by
  let Y := spin X σ β
  let v := fun t => Y.eval (u t β)
  let w := fun t => V u t β
  apply up_on_interval (f := fun t => σ * det2 (v t) (w t)) hT
  · have he : w 0 = 0 := ((hasDerivAt_const β p).congr_of_eventuallyEq
      (show u 0 =ᶠ[𝓝 β] fun _ => p from hz)).deriv
    simp [he,det2]
  intro t ht
  let A := Y.fderivCLM (u t β)
  have h₁ : HasDerivAt v (A (v t)) t :=
    (Y.hasFDerivAt_eval _).comp_hasDerivAt t (hd.self_of_nhds t ht)
  have hu : HasDerivAt (u t) (w t) β :=
    (dx ((hc t ht).differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have h₂ : HasDerivAt w (A (w t)+σ • quarter (v t)) t :=
    mixed (hc t ht) (hd.mono fun _ h => h t ht) (d_spin hu)
  refine ⟨_,(d_det h₁ h₂).const_mul σ,fun he => ?_⟩
  have hl : det2 (v t) (A (w t)+σ • quarter (v t)) =
      det2 (v t) (A (w t)) + σ * sizeSq (v t) := by
    dsimp [det2,quarter,sizeSq]; ring
  rw [hl,← add_assoc,det2_linear_add_det2_linear,mul_add,mul_left_comm σ,he,
    mul_zero,zero_add,← mul_assoc,show σ * σ = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
  exact sizeSq_pos (hn _ ht)

end DH5
end
