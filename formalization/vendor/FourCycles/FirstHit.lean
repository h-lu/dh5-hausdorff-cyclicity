module

public import FourCycles.Projection
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section

/-!
# First returns and closed trajectory segments
Local Lipschitz uniqueness suffices. The ambient field need not be complete.
-/

namespace FourCycles.Field

open Set Filter
open scoped Topology

variable {F : Field} {f g : ℝ → Plane} {a b : ℝ}

private theorem lipschitz_segments (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    ∃ K, LipschitzOnWith K F.eval (f '' Icc a b ∪ g '' Icc a b) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hf).union (isCompact_Icc.image_of_continuousOn hg))
    F.smooth.locallyLipschitz.locallyLipschitzOn

theorem segment_unique (hf : ∀ t ∈ Icc a b, HasDerivAt f (F.eval (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (F.eval (g t)) t) (h : f a = g a) :
    EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := lipschitz_segments (F := F) cf cg
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F.eval)
    (s := fun _ => f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hK) cf
    (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h

theorem segment_unique_left (hf : ∀ t ∈ Icc a b, HasDerivAt f (F.eval (f t)) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (F.eval (g t)) t) (h : f b = g b) :
    EqOn f g (Icc a b) := by
  have cf : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := lipschitz_segments (F := F) cf cg
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F.eval)
    (s := fun _ => f '' Icc a b ∪ g '' Icc a b) (fun _ _ => hK) cf
    (fun t ht => (hf t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ioc_subset_Icc_self ht, rfl⟩) cg
    (fun t ht => (hg t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inr ⟨t, Ioc_subset_Icc_self ht, rfl⟩) h

theorem Solution.shift (hf : F.Solution f) (s : ℝ) : F.Solution (fun t => f (t + s)) :=
  fun t => (hf (t + s)).comp_add_const t s

theorem Solution.unique (hf : F.Solution f) (hg : F.Solution g) (h : f a = g a) : f = g := by
  funext t
  rcases le_total a t with ht | ht
  · exact segment_unique (fun s _ => hf s) (fun s _ => hg s) h ⟨ht, le_rfl⟩
  · exact segment_unique_left (fun s _ => hf s) (fun s _ => hg s) h ⟨le_rfl, ht⟩

theorem PeriodicOrbit.eq_of_mem {Γ Γ' : Orbit} {x : Plane} (hΓ : F.PeriodicOrbit Γ)
    (hΓ' : F.PeriodicOrbit Γ') (hx : x ∈ Γ) (hx' : x ∈ Γ') : Γ = Γ' := by
  obtain ⟨f, hf, _, _, rfl⟩ := hΓ
  obtain ⟨g, hg, _, _, rfl⟩ := hΓ'
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hx'
  have he := (hf.shift a).unique (hg.shift b) (a := 0) (by simp [ha, hb])
  have hr (k : ℝ → Plane) (s : ℝ) : range (fun t => k (t + s)) = range k := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact mem_range_self _
    · rintro ⟨t, rfl⟩; exact ⟨t - s, by simp⟩
  rw [← hr f a, ← hr g b, he]

variable {S : Set Plane} {x y z : Plane}

theorem FirstHit.mem_orbit {Γ : Orbit} (h : F.FirstHit S x y) (hΓ : F.PeriodicOrbit Γ)
    (hx : x ∈ Γ) : y ∈ Γ := by
  obtain ⟨f, hf, _, _, rfl⟩ := hΓ
  obtain ⟨s, hs⟩ := hx
  obtain ⟨T, ht, g, h₀, hT, hg, _⟩ := h
  have he := segment_unique hg (fun t _ => hf.shift s t) (by simp [hs, h₀])
  exact ⟨T+s, (he (right_mem_Icc.mpr ht.le)).symm.trans hT⟩

private theorem end_eq_of_shorter {T U : ℝ} (ht : 0 < T) (hle : T ≤ U)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (F.eval (f t)) t)
    (hg : ∀ t ∈ Icc 0 U, HasDerivAt g (F.eval (g t)) t) (h₀ : f 0 = g 0)
    (hs : f T ∈ S) (hn : ∀ t ∈ Ioo 0 U, g t ∉ S) : f T = g U := by
  have he := segment_unique hf (fun t h => hg t ⟨h.1, h.2.trans hle⟩) h₀
  have he' := he (right_mem_Icc.mpr ht.le)
  rcases hle.lt_or_eq with hlt | rfl
  · exact (hn T ⟨ht, hlt⟩ (he' ▸ hs)).elim
  · exact he'

theorem FirstHit.unique (h : F.FirstHit S x y) (h' : F.FirstHit S x z)
    (hy : y ∈ S) (hz : z ∈ S) : y = z := by
  obtain ⟨T, ht, f, hf, rfl, df, hf'⟩ := h
  obtain ⟨U, hu, g, hg, rfl, dg, hg'⟩ := h'
  rcases le_total T U with hle | hle
  · exact end_eq_of_shorter ht hle df dg (hf.trans hg.symm) hy hg'
  · exact (end_eq_of_shorter hu hle dg df (hg.trans hf.symm) hz hf').symm

private theorem start_eq_of_shorter {T U : ℝ} (ht : 0 < T) (hle : T ≤ U)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (F.eval (f t)) t)
    (hg : ∀ t ∈ Icc 0 U, HasDerivAt g (F.eval (g t)) t) (hend : f T = g U)
    (hs : f 0 ∈ S) (hn : ∀ t ∈ Ioo 0 U, g t ∉ S) : f 0 = g 0 := by
  have hd (t) (hh : t ∈ Icc 0 T) :
      HasDerivAt (fun s => g (s + (U - T))) (F.eval (g (t + (U - T)))) t := by
    apply HasDerivAt.comp_add_const
    exact hg _ ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have he := segment_unique_left hf hd (by simpa using hend)
  have he' : f 0 = g (U - T) := by simpa using he (left_mem_Icc.mpr ht.le)
  rcases hle.lt_or_eq with hlt | rfl
  · exact (hn (U - T) ⟨by linarith, by linarith⟩ (he' ▸ hs)).elim
  · simpa using he'

theorem FirstHit.injective (h : F.FirstHit S x y) (h' : F.FirstHit S z y)
    (hx : x ∈ S) (hz : z ∈ S) : x = z := by
  obtain ⟨T, ht, f, rfl, hf, df, hf'⟩ := h
  obtain ⟨U, hu, g, rfl, hg, dg, hg'⟩ := h'
  rcases le_total T U with hle | hle
  · exact start_eq_of_shorter ht hle df dg (hf.trans hg.symm) hx hg'
  · exact (start_eq_of_shorter hu hle dg df (hg.trans hf.symm) hz hf').symm

/-- Extend a closed solution segment by its period. At the seam the two
derivatives match because the equation is autonomous. -/
theorem extend_closed {T : ℝ} (hT : 0 < T) (he : f T = f 0)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (F.eval (f t)) t) :
    ∃ g : ℝ → Plane, F.Solution g ∧ Function.Periodic g T ∧
      EqOn g f (Icc 0 T) ∧ range g = f '' Ico 0 T := by
  let g (t : ℝ) := f (toIcoMod hT 0 t)
  have hp : Function.Periodic g T := fun t => congrArg f (toIcoMod_add_right hT 0 t)
  have hc : EqOn g f (Ico 0 T) := by
    intro t ht
    exact congrArg f ((toIcoMod_eq_self hT).mpr (by simpa using ht))
  have h₀ := hc (left_mem_Ico.mpr hT)
  have hcc : EqOn g f (Icc 0 T) := by
    intro t ht
    rcases ht.2.lt_or_eq with hh | rfl
    · exact hc ⟨ht.1, hh⟩
    · simpa [he, h₀] using hp 0
  have hright (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt g (F.eval (g t)) (Icc 0 T) t := by
    rw [hcc ht]
    exact (hf t ht).hasDerivWithinAt.congr_of_mem (fun _ hu => hcc hu) ht
  have hleft : HasDerivWithinAt g (F.eval (g 0)) (Icc (-T) 0) 0 := by
    have hg : HasDerivAt (fun t => f (t + T)) (F.eval (g 0)) 0 := by
      apply HasDerivAt.comp_add_const
      rw [zero_add, h₀, ← he]
      exact hf T (right_mem_Icc.mpr hT.le)
    refine hg.hasDerivWithinAt.congr_of_mem ?_ ⟨neg_nonpos.mpr hT.le, le_rfl⟩
    intro t ht
    exact (hp t).symm.trans (hcc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hd (t) (ht : t ∈ Ico 0 T) : HasDerivAt g (F.eval (g t)) t := by
    rcases ht.1.eq_or_lt with rfl | hpos
    · have hu := hleft.union (hright 0 (left_mem_Icc.mpr hT.le))
      rw [Icc_union_Icc_eq_Icc (neg_nonpos.mpr hT.le) hT.le] at hu
      exact hu.hasDerivAt (Icc_mem_nhds (neg_neg_of_pos hT) hT)
    · exact (hright t (Ico_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds hpos ht.2)
  refine ⟨g, ?_, hp, hcc, ?_⟩
  · intro t
    let m : ℤ := toIcoDiv hT 0 t
    have hm (s : ℝ) : g (s - m • T) = g s := congrArg f (toIcoMod_sub_zsmul hT 0 s m)
    have ha := hd _ (toIcoMod_mem_Ico' hT t)
    change HasDerivAt g (F.eval (g (t - m • T))) (t - m • T) at ha
    rw [hm] at ha
    simpa only [hm] using ha.comp_sub_const t (m • T)
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩; exact ⟨_, toIcoMod_mem_Ico' hT t, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact ⟨t, hc ht⟩

/-- The first return condition gives nonconstancy and a unique section
crossing, including when the parameterization is repeated. -/
theorem FirstHit.periodic (h : F.FirstHit S x x) (hx : x ∈ S) :
    ∃ Γ, F.PeriodicOrbit Γ ∧ Γ ∩ S = {x} := by
  obtain ⟨T, ht, f, h₀, hT, hf, hno⟩ := h
  obtain ⟨g, hg, hp, he, hr⟩ := extend_closed ht (hT.trans h₀.symm) hf
  have hm : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hstart : g 0 = x := (he (left_mem_Icc.mpr ht.le)).trans h₀
  have hnot : g (T / 2) ∉ S := by
    rw [he (Ioo_subset_Icc_self hm)]
    exact hno _ hm
  refine ⟨range g, ⟨g, hg, ⟨0, T/2, fun e => hnot (e ▸ hstart.symm ▸ hx)⟩,
    ⟨T, ht, hp⟩, rfl⟩, ?_⟩
  apply Subset.antisymm
  · rw [hr]
    rintro z ⟨⟨t, hh, rfl⟩, hz⟩
    rcases hh.1.eq_or_lt with rfl | hpos
    · exact mem_singleton_iff.mpr h₀
    · exact (hno t ⟨hpos, hh.2⟩ hz).elim
  · exact singleton_subset_iff.mpr ⟨⟨0, hstart⟩, hx⟩

end FourCycles.Field
