module

public import Solution.Chords

/-! ### The bounded complementary region, convexity and strict angular motion -/

@[expose] public section
noncomputable section
open Set Filter Topology I41

namespace DH5

/-- Reorder the two sextuples of coefficients, retaining the original time. -/
def asField (X : QuadField) : FourCycles.Field :=
  ⟨⟨X.p20, X.p11, X.p02, X.p10, X.p01, X.p00⟩,
   ⟨X.q20, X.q11, X.q02, X.q10, X.q01, X.q00⟩⟩

open FourCycles
theorem eval_asField (X : QuadField) : (asField X).eval = X.eval := by
  funext p
  ext <;> dsimp [asField, Field.eval, Poly.eval, QuadField.eval] <;> ring

theorem tr_asField (X : QuadField) (p : Point) : (asField X).trace p = tr X p := by
  rw [tr, (X.hasFDerivAt_eval p).fderiv]
  dsimp [asField, Field.trace, Poly.dx, Poly.dy, QuadField.fderivCLM_apply]
  ring

theorem jac_asField (X : QuadField) (p : Point) : (asField X).det p = jac X p := by
  rw [jac, (X.hasFDerivAt_eval p).fderiv]
  dsimp [asField, Field.det, Poly.dx, Poly.dy, QuadField.fderivCLM_apply, det2]
  ring

theorem exists_loop {X : QuadField} {C : DH5.Orbit} (hC : IsPeriodicOrbit X C) :
    ∃ γ : Loop (asField X), C = range γ.z := by
  obtain ⟨z,T,hT,hd,hp,rfl,t,ht⟩ := hC
  have hsol : (asField X).Solution z := by rw [Field.Solution, eval_asField]; exact hd
  exact ⟨⟨z,hsol,⟨t,0,ht⟩,T,hT,hp⟩,rfl⟩

namespace Disk
variable {F : FourCycles.Field} (γ : Loop F)

theorem strict_iff_inside {p : Plane} :
    (∀ B : Frame, ∃ s, B.y p < B.y (γ.z s)) ↔ inside (range γ.z) p := by
  refine ⟨fun h => ?_, fun hp B => (B.surrounds_level (L := γ) hp).2⟩
  obtain ⟨B,hB⟩ := radial_frame F
  obtain ⟨a,b,ha,hb,ha',hb'⟩ := B.strict_chord γ h
  apply B.chords_surrounds hB γ ⟨a,b,ha,hb,ha'.le,hb'.le⟩
  rintro ⟨t,rfl⟩
  obtain ⟨s⟩ := B.nonempty_span γ hB
  rcases s.two_hits ha hb with he|he|he
  · exact ha'.ne (congrArg B.x he)
  · exact (ha'.trans hb').ne (congrArg B.x he)
  · exact hb'.ne (congrArg B.x he)

theorem eq_chords {B : Frame} (hB : F.T B.v = 0) : disk (range γ.z) = B.chords γ := by
  apply Subset.antisymm
  · rintro p (⟨t,rfl⟩ | hp)
    · exact ⟨t,t,rfl,rfl,le_rfl,le_rfl⟩
    obtain ⟨a,b,ha,hb,ha',hb'⟩ := B.strict_chord γ ((strict_iff_inside γ).mpr hp)
    exact ⟨a,b,ha,hb,ha'.le,hb'.le⟩
  · intro p hp
    by_cases h : p ∈ range γ.z
    · exact Or.inl h
    exact Or.inr (B.chords_surrounds hB γ hp h)

theorem compact : IsCompact (disk (range γ.z)) := by
  obtain ⟨B,hB⟩ := radial_frame F
  rw [eq_chords γ hB]
  exact B.chords_compact γ

theorem bound (B : Frame) {t : ℝ} (ht : ∀ r, B.y (γ.z r) ≤ B.y (γ.z t))
    {p : Plane} (hp : p ∈ disk (range γ.z)) :
    B.y p ≤ B.y (γ.z t) ∧ (B.y p = B.y (γ.z t) → p = γ.z t) := by
  rcases hp with ⟨s,rfl⟩ | hp
  · exact ⟨ht s,fun h => B.max_unique γ (fun r => (ht r).trans h.ge) ht⟩
  obtain ⟨s,hs⟩ := (strict_iff_inside γ).mpr hp B
  exact ⟨(hs.trans_le (ht s)).le,fun h => ((hs.trans_le (ht s)).ne h).elim⟩

theorem interior_eq : interior (disk (range γ.z)) = {p | inside (range γ.z) p} := by
  ext p
  constructor
  · intro hp
    apply (strict_iff_inside γ).mp
    intro B
    have hc : Continuous (fun r : ℝ => p + r • B.w) := by fun_prop
    have hh : ∀ᶠ r in 𝓝 (0:ℝ), p + r • B.w ∈ disk (range γ.z) :=
      hc.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.mp hp)
    obtain ⟨r,hr,hr'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (hh.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨t,ht⟩ := Frame.Loop_max γ B.y B.y_cont
    refine ⟨t, lt_of_lt_of_le ?_ (bound γ B ht hr').1⟩
    rw [B.y_ray, show B.y B.w = 1 from B.det, mul_one]
    exact lt_add_of_pos_right _ hr
  · intro hp
    obtain ⟨B,hB⟩ := radial_frame F
    have hd : p ∈ disk (range γ.z) := Or.inr hp
    rw [eq_chords γ hB] at hd ⊢
    exact B.chords_interior hB γ hd hp.1

theorem frontier_eq : frontier (disk (range γ.z)) = range γ.z := by
  rw [frontier, (compact γ).isClosed.closure_eq, interior_eq]
  ext p
  exact ⟨fun ⟨h,h'⟩ => h.resolve_right h', fun h => ⟨Or.inl h, fun hi => hi.1 h⟩⟩

theorem strictConvex : StrictConvex ℝ (disk (range γ.z)) := by
  intro p hp q hq hpq a b ha hb hab
  rw [interior_eq]
  apply (strict_iff_inside γ).mp
  intro B
  obtain ⟨t,ht⟩ := Frame.Loop_max γ B.y B.y_cont
  obtain ⟨hp',hp''⟩ := bound γ B ht hp
  obtain ⟨hq',hq''⟩ := bound γ B ht hq
  refine ⟨t, ?_⟩
  have he : B.y (a • p + b • q) = a * B.y p + b * B.y q := by dsimp [Frame.y,wedge]; ring
  rw [he]
  calc
    _ < a * B.y (γ.z t) + b * B.y (γ.z t) := by
      rcases hp'.eq_or_lt with h|h
      · rw [h]
        exact add_lt_add_right (mul_lt_mul_of_pos_left
          (hq'.lt_of_ne fun e => hpq ((hp'' h).trans (hq'' e).symm)) hb) _
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
        (mul_le_mul_of_nonneg_left hq' hb.le)
    _ = B.y (γ.z t) := by rw [← add_mul,hab,one_mul]
end Disk

/-- Lemma 2.1. No isolation or trace condition on the periodic orbit is required. -/
theorem periodic_disk : PeriodicDisk := by
  intro X C hC
  obtain ⟨γ,rfl⟩ := exists_loop hC
  obtain ⟨m,he,hm⟩ := γ.encloses
  have hg := enclosed_good (L := γ) hm he
  refine ⟨Disk.compact γ, Disk.strictConvex γ, Disk.frontier_eq γ, Disk.interior_eq γ,
    m, hm, eval_asField X ▸ he, ?_, ?_, ?_⟩
  · intro z hz h
    exact enclosed_unique (L := γ) hz (by rw [eval_asField]; exact h) hm he
  · rw [← tr_asField, ← jac_asField]
    exact hg.2
  obtain ⟨B,hB⟩ := radial_frame (asField X)
  rw [Disk.eq_chords γ hB]
  have ha (p : Point) (hp : p ∈ B.chords γ) (hn : p ≠ m) :
      0 < (asField X).Y.dx m * det2 (p-m) (X.eval p) := by
    rw [← eval_asField]
    exact B.chords_angular hB γ hm he hp hn
  by_cases h : 0 < (asField X).Y.dx m
  · refine ⟨1, Or.inl rfl, fun p hp hn => ?_⟩
    rw [turns, one_mul]
    exact pos_of_mul_pos_right (ha p hp hn) h.le
  · refine ⟨-1, Or.inr rfl, fun p hp hn => ?_⟩
    rw [turns, neg_one_mul, neg_pos]
    exact neg_of_mul_pos_right (ha p hp hn) (le_of_not_gt h)
end DH5
end
