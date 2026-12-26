module

public import FourCycles.Disk
public import FourCycles.Counting
public import FourCycles.Flow

@[expose] public section

/-!
# Separating nests and continuing their marks (§§2.1–2.2)

In a frame with a real radial direction, the normal slope strictly
separates any two nests. This gives disjoint compact convex supersets
for a finite selection. The closed height projection contains no other
equilibrium, so modestly enlarging the bounding box gives stability of
the mark under continuous changes of the coefficients.
-/

namespace FourCycles

open Set Filter
open scoped Topology

variable {F : Field}

/-- The sign of the affine rotation form on a periodic orbit is given
by its mark, independently of which orbit in that nest was chosen. -/
theorem rotation_aligned {Γ : Orbit} {a z : Plane} (hp : F.PeriodicOrbit Γ)
    (hs : Surrounds Γ a) (he : F.eval a = 0) (B : Frame) (hB : F.T B.v = 0) (hz : z ∈ Γ) :
    0 < F.Y.dx a * F.rotation z B.v := by
  obtain ⟨u, hu, hm, ⟨T, ht, hper⟩, rfl⟩ := hp
  let L : Loop F := ⟨u, hu, hm, T, ht, hper⟩
  have ha := good_rotation (enclosed_good (L := L) hs he) B.nonzero
  have hn : F.Y.dx a ≠ 0 := left_ne_zero_of_mul ha.ne'
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := B.surrounds_level (L := L) hs
  obtain ⟨t, ht⟩ := intermediate_value_univ l r (B.y_cont.comp L.continuous) ⟨hl.le, hr.le⟩
  change B.y (L.z t) = B.y a at ht
  let f := fun s => F.Y.dx a * B.slope F (B.y (L.z s))
  have hc : Continuous f := continuous_const.mul ((B.slope_cont F).comp (B.y_cont.comp L.continuous))
  obtain ⟨s, rfl⟩ := hz
  have hpos : 0 < f t := by unfold f; rw [ht, B.slope_eq hB]; exact ha
  rw [← B.slope_eq hB]
  change 0 < f s
  by_contra! h
  obtain ⟨w, hw⟩ := intermediate_value_univ s t hc ⟨h, hpos.le⟩
  exact mul_ne_zero hn (B.slope_ne hB L w) hw

private theorem compact_half {m : ℕ} (hm : 0 < m) (Γ : Fin m → Orbit) {a : Plane}
    (ha : ∀ i, Γ i ∈ F.nest a) (B : Frame) (hB : F.T B.v = 0) :
    ∃ K : Set Plane, Convex ℝ K ∧ IsCompact K ∧ (∀ i, Γ i ⊆ K) ∧
      ∀ z ∈ K, 0 < F.Y.dx a * F.rotation z B.v := by
  let f := fun z => F.Y.dx a * F.rotation z B.v
  have hc : Continuous f := by unfold f Field.rotation Poly.tangent Poly.dx Poly.dy; fun_prop
  let S := ⋃ i, Γ i
  have hK : IsCompact S := by
    apply isCompact_iUnion
    intro i
    obtain ⟨z, hz, hu, ⟨T, ht, hp⟩, he⟩ := (ha i).1.1
    rw [← he]
    exact (Loop.mk z hz hu T ht hp).compact
  have hn : S.Nonempty := by
    let i : Fin m := ⟨0, hm⟩
    obtain ⟨z, _, _, _, he⟩ := (ha i).1.1
    exact ⟨z 0, mem_iUnion.mpr ⟨i, he ▸ mem_range_self 0⟩⟩
  obtain ⟨z, hz, hl⟩ := hK.exists_isMinOn hn hc.continuousOn
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have hp : 0 < f z := rotation_aligned (ha i).1.1 (ha i).2.2 (ha i).2.1 B hB hi
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  have hv : Convex ℝ {x | f z ≤ f x} := by
    intro x hx y hy u v hu hv he
    have ha : f (u • x + v • y) = u*f x + v*f y := by
      have ev : v = 1 - u := by linarith
      rw [ev]
      dsimp [f, Field.rotation, Poly.tangent, Poly.dx, Poly.dy]
      ring
    change f z ≤ f (u • x + v • y)
    rw [ha]
    calc
      _ = u*f z + v*f z := by rw [← add_mul, he, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
  exact ⟨Metric.closedBall 0 r ∩ {x | f z ≤ f x}, (convex_closedBall _ _).inter hv,
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc),
    fun i x hx => ⟨hr (mem_iUnion.mpr ⟨i, hx⟩), hl (mem_iUnion.mpr ⟨i, hx⟩)⟩,
    fun x hx => hp.trans_le hx.2⟩

/-- Simultaneous strict separation for finite selections in two nests. -/
theorem separated_families {a b : Plane} (hab : a ≠ b) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Γ : Fin m → Orbit) (Λ : Fin n → Orbit) (ha : ∀ i, Γ i ∈ F.nest a)
    (hb : ∀ i, Λ i ∈ F.nest b) :
    ∃ K H, Convex ℝ K ∧ Convex ℝ H ∧ IsCompact K ∧ IsCompact H ∧ Disjoint K H ∧
      (∀ i, Γ i ⊆ K) ∧ (∀ i, Λ i ⊆ H) := by
  obtain ⟨B, hB⟩ := radial_frame F
  obtain ⟨K, hk, hk', hka, hks⟩ := compact_half hm Γ ha B hB
  obtain ⟨H, hh, hh', hhb, hhs⟩ := compact_half hn Λ hb B hB
  have ha' : a ∈ F.good := (disk_marks F).subset_good ⟨_, ha ⟨0, hm⟩⟩
  have hb' : b ∈ F.good := (disk_marks F).subset_good ⟨_, hb ⟨0, hn⟩⟩
  refine ⟨K, H, hk, hh, hk', hh', Set.disjoint_left.mpr ?_, hka, hhb⟩
  intro z hz hz'
  have h := mul_pos (hks z hz) (hhs z hz')
  rw [mul_mul_mul_comm, ← pow_two] at h
  exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg (good_opposite ha' hb' hab).le (sq_nonneg _))

namespace Frame

variable (B : Frame)

/-- Any equilibrium projecting into the closed height interval in a
radial frame is the mark. -/
theorem projected_enclosed (hB : F.T B.v = 0) (L : Loop F) {p : Plane}
    (he : F.eval p = 0) (hp : ∃ t, B.y (L.z t) = B.y p) : Surrounds (range L.z) p := by
  obtain ⟨t, ht⟩ := hp
  have hn : p ∉ range L.z := by
    rintro ⟨s, rfl⟩
    exact L.regular s he
  have hs : B.slope F (B.y p) ≠ 0 := ht ▸ B.slope_ne hB L t
  have hd := B.normal_from_foot hB (p := p) rfl hs
  rw [he, show B.y 0 = 0 by simp [y, wedge]] at hd
  have hf : p = B.foot F (B.y p) := B.point_eq
    (sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hs)) (B.foot_y F (B.y p)).symm
  have hturn : B.y (F.eval (L.z t)) ≠ 0 :=
    fun h => hn ⟨t, (B.eq_foot hB L ht h).trans hf.symm⟩
  have hlo : ∃ s, B.y (L.z s) < B.y p := by
    by_contra! h
    have hm : IsLocalMin (fun s => B.y (L.z s)) t := Eventually.of_forall fun s => ht.le.trans (h s)
    exact hturn (hm.hasDerivAt_eq_zero (B.y_deriv L t))
  have hhi : ∃ s, B.y p < B.y (L.z s) := by
    by_contra! h
    have hm : IsLocalMax (fun s => B.y (L.z s)) t := Eventually.of_forall fun s => (h s).trans ht.ge
    exact hturn (hm.hasDerivAt_eq_zero (B.y_deriv L t))
  obtain ⟨⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩ := B.foot_straddled hB L hlo hhi
  rw [← hf] at hl' hr'
  exact B.chords_surrounds hB L ⟨l, r, hl, hr, hl'.le, hr'.le⟩ hn

def flip : Frame := ⟨-B.w, B.v, by
  have h := B.det
  dsimp [wedge] at h ⊢
  linarith⟩

@[simp] theorem flip_y (p : Plane) : B.flip.y p = B.x p := by
  dsimp [flip, y, x, wedge]
  ring

theorem inside_interval {Γ : Orbit} {a : Plane} (ha : Surrounds Γ a) {l r : ℝ}
    (h : ∀ p ∈ Γ, B.y p ∈ Ioo l r) : B.y a ∈ Ioo l r := by
  obtain ⟨s, hs, hs'⟩ := B.surrounds_ray ha (-1) (by norm_num)
  obtain ⟨t, ht, ht'⟩ := B.surrounds_ray ha 1 (by norm_num)
  have hl := (h _ hs').1
  have hr := (h _ ht').2
  rw [y_point] at hl hr
  constructor <;> linarith

end Frame

/-- Uniformity in both the field and the orbit. The set in the
conclusion can be used for any enclosed equilibrium of a nearby field. -/
theorem mark_persistence {Γ : Orbit} {a : Plane} (hp : F.PeriodicOrbit Γ)
    (hs : Surrounds Γ a) (he : F.eval a = 0) {U : Set Plane} (hU : IsOpen U) (ha : a ∈ U) :
    ∃ V : Set Plane, IsOpen V ∧ Γ ⊆ V ∧ ∀ᶠ c in 𝓝 (Flow.coefficients F),
      ∀ Γ' ⊆ V, ∀ b, Surrounds Γ' b → (Flow.field c).eval b = 0 → b ∈ U := by
  obtain ⟨z, hz, hm, ⟨T, hT, hp⟩, rfl⟩ := hp
  let L : Loop F := ⟨z, hz, hm, T, hT, hp⟩
  obtain ⟨B, hB⟩ := radial_frame F
  obtain ⟨l, hl⟩ := Frame.Loop_min L _ B.y_cont
  obtain ⟨r, hr⟩ := Frame.Loop_max L _ B.y_cont
  obtain ⟨m, hm⟩ := Frame.Loop_min L _ B.x_cont
  obtain ⟨n, hn⟩ := Frame.Loop_max L _ B.x_cont
  let x₀ := B.x (L.z m) - 1
  let x₁ := B.x (L.z n) + 1
  let y₀ := B.y (L.z l)
  let y₁ := B.y (L.z r)
  let K := (fun p : Plane => B.point p.1 p.2) '' (Icc x₀ x₁ ×ˢ Icc (y₀ - 1) (y₁ + 1))
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by unfold Frame.point; fun_prop)
  let f := Flow.coefficients F
  let P := fun (c : Flow.Coeff × ℝ) (p : Plane) =>
    p ∈ U ∨ (Flow.field c.1).eval p ≠ 0 ∨ B.y p < y₀ - c.2 ∨ y₁ + c.2 < B.y p
  have hv : ∀ᶠ c in 𝓝 (f, (0:ℝ)), ∀ p ∈ K, P c p := by
    apply hk.eventually_forall_of_forall_eventually
    intro p _
    let w := ((f, (0:ℝ)), p)
    have hb : Continuous (fun q : (Flow.Coeff × ℝ) × Plane => B.y q.2) := B.y_cont.comp continuous_snd
    have hc : Continuous (fun q : (Flow.Coeff × ℝ) × Plane => q.1.2) := continuous_snd.comp continuous_fst
    by_cases hh : (Flow.field f).eval p = 0
    · by_cases h₀ : B.y p < y₀
      · have ha' : ∀ᶠ q in 𝓝 w, B.y q.2 < y₀ - q.1.2 :=
          hb.continuousAt.eventually_lt (continuous_const.sub hc).continuousAt (by simpa [w] using h₀)
        exact ha'.mono fun q hq => Or.inr (Or.inr (Or.inl hq))
      by_cases h₁ : y₁ < B.y p
      · have ha' : ∀ᶠ q in 𝓝 w, y₁ + q.1.2 < B.y q.2 :=
          (continuous_const.add hc).continuousAt.eventually_lt hb.continuousAt (by simpa [w] using h₁)
        exact ha'.mono fun q hq => Or.inr (Or.inr (Or.inr hq))
      have hi := intermediate_value_univ l r (B.y_cont.comp L.continuous)
        (show B.y p ∈ Icc y₀ y₁ from ⟨le_of_not_gt h₀, le_of_not_gt h₁⟩)
      have hs' := B.projected_enclosed hB L hh hi
      have he' := enclosed_unique hs' (show F.eval p = 0 from hh) hs he
      have hx : ∀ᶠ q in 𝓝 w, q.2 ∈ U := continuous_snd.continuousAt.eventually (hU.mem_nhds (show p ∈ U from he' ▸ ha))
      exact hx.mono fun q hq => Or.inl hq
    · have hec : Continuous (fun q : (Flow.Coeff × ℝ) × Plane => (Flow.field q.1.1).eval q.2) := by
        unfold Field.eval Poly.eval Flow.field
        fun_prop
      have hx : ∀ᶠ q in 𝓝 w, (Flow.field q.1.1).eval q.2 ≠ 0 := hec.continuousAt.eventually_ne hh
      exact hx.mono fun q hq => Or.inr (Or.inl hq)
  obtain ⟨A, hA, C, hC, hAC⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨δ, hd, hd'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    ((show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ C from hC).filter_mono nhdsWithin_le_nhds)).exists
  let V := B.x ⁻¹' Ioo x₀ x₁ ∩ B.y ⁻¹' Ioo (y₀ - δ) (y₁ + δ)
  refine ⟨V, (isOpen_Ioo.preimage B.x_cont).inter (isOpen_Ioo.preimage B.y_cont), ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    change B.x (L.z s) ∈ Ioo x₀ x₁ ∧ B.y (L.z s) ∈ Ioo (y₀ - δ) (y₁ + δ)
    exact ⟨⟨(sub_lt_self _ zero_lt_one).trans_le (hm s), (hn s).trans_lt (lt_add_of_pos_right _ zero_lt_one)⟩,
      ⟨(sub_lt_self _ hd.1).trans_le (hl s), (hr s).trans_lt (lt_add_of_pos_right _ hd.1)⟩⟩
  filter_upwards [hA] with c hc Γ' hΓ b hb he
  have hy := B.inside_interval hb (fun _ hp => (hΓ hp).2)
  have hx : B.x b ∈ Ioo x₀ x₁ := by
    rw [← B.flip_y]
    apply B.flip.inside_interval hb
    intro p hp
    rw [B.flip_y]
    exact (hΓ hp).1
  have hk : b ∈ K := ⟨(B.x b, B.y b), ⟨⟨hx.1.le, hx.2.le⟩,
    (sub_le_sub_left hd.2.le _).trans hy.1.le, hy.2.le.trans (add_le_add_right hd.2.le _)⟩, B.point_xy _⟩
  rcases hAC (show (c,δ) ∈ A ×ˢ C from ⟨hc, hd'⟩) b hk with h | h | h | h
  · exact h
  · exact (h he).elim
  · exact (hy.1.not_gt h).elim
  · exact (hy.2.not_gt h).elim

end FourCycles
