module

public import FourCycles.Projection

@[expose] public section

/-!
# Type and uniqueness of an enclosed equilibrium (Lemma 2.1)

A real eigenvector would force the normal velocity to keep one sign on
the line through the equilibrium. For uniqueness, use a direction in
which the quadratic part is radial. The linear slope of the normal
velocity in this direction cannot vanish anywhere in the height
projection and therefore keeps one sign there.
-/

namespace FourCycles

open Set Filter
open scoped Topology

variable {F : Field}

namespace Frame

/-- A ray going to infinity from an enclosed point must meet the orbit. -/
theorem surrounds_ray (B : Frame) {Γ : Orbit} {a : Plane} (ha : Surrounds Γ a)
    (e : ℝ) (he : e^2 = 1) : ∃ s : ℝ, 0 < s ∧ B.point (B.x a) (B.y a + e * s) ∈ Γ := by
  by_contra! h
  let f : ℝ → Plane := fun s => B.point (B.x a) (B.y a + e * s)
  have hf : Continuous f := by unfold f point; fun_prop
  have hf0 : f 0 = a := by simp [f]
  have hs : f '' Ici 0 ⊆ connectedComponentIn Γᶜ a := by
    apply (isPreconnected_Ici.image _ hf.continuousOn).subset_connectedComponentIn
      ⟨0, le_rfl, hf0⟩
    rintro _ ⟨s, hs, rfl⟩
    change 0 ≤ s at hs
    rcases eq_or_lt_of_le hs with rfl | hs
    · rw [hf0]; exact ha.1
    · exact h s hs
  let g := fun p => e * (B.y p - B.y a)
  have hg : Continuous g := continuous_const.mul (B.y_cont.sub continuous_const)
  have hgf (s : ℝ) : g (f s) = s := by
    simp only [g, f, y_point, add_sub_cancel_left, ← mul_assoc, ← pow_two, he, one_mul]
  obtain ⟨m, hm⟩ := (ha.2.isCompact_closure.image hg).bddAbove
  have hb := hm (mem_image_of_mem g (subset_closure (hs (mem_image_of_mem f
    (show |m| + 1 ∈ Ici 0 by exact add_nonneg (abs_nonneg m) zero_le_one)))))
  rw [hgf] at hb
  linarith only [hb, le_abs_self m]

theorem surrounds_level (B : Frame) {L : Loop F} {a : Plane}
    (ha : Surrounds (range L.z) a) :
    (∃ t, B.y (L.z t) < B.y a) ∧ (∃ t, B.y a < B.y (L.z t)) := by
  obtain ⟨s, hs, t, ht⟩ := B.surrounds_ray ha (-1) (by norm_num)
  obtain ⟨u, hu, v, hv⟩ := B.surrounds_ray ha 1 (by norm_num)
  exact ⟨⟨t, by rw [ht, y_point]; linarith⟩, ⟨v, by rw [hv, y_point]; linarith⟩⟩

theorem rotation_ne_zero (B : Frame) {L : Loop F} {a : Plane}
    (ha : Surrounds (range L.z) a) (he : F.eval a = 0) : F.rotation a B.v ≠ 0 := by
  intro hr
  have hn {q : Plane} (hq : B.y q = B.y a) :
      B.y (F.eval q) = F.T B.v * (B.x q - B.x a)^2 := by
    rw [B.normal_eq F hq, he, hr]
    simp [y, wedge]
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := B.surrounds_level ha
  have hc : Continuous (fun u => B.y (L.z u)) := B.y_cont.comp L.continuous
  have ht' : F.T B.v ≠ 0 := by
    intro hz
    obtain ⟨u, hu⟩ := intermediate_value_univ s t hc ⟨hs.le, ht.le⟩
    apply B.not_invariant L u
    intro d
    rw [hn ((B.y_point _ _).trans hu), hz, zero_mul]
  have hn' (u : ℝ) (hu : B.y (L.z u) = B.y a) : deriv (fun s => B.y (L.z s)) u ≠ 0 := by
    have hx : B.x (L.z u) ≠ B.x a := fun h => ha.1 ⟨u, B.point_eq h hu⟩
    rw [(B.y_deriv L u).deriv, hn hu]
    exact mul_ne_zero ht' (pow_ne_zero _ (sub_ne_zero.mpr hx))
  obtain ⟨⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩ :=
    level_crossings hc L.pos (fun u => congrArg B.y (L.per u)) ⟨s, hs⟩ ⟨t, ht⟩
      (Or.inl fun u hu hd => (hn' u hu hd).elim)
  rw [(B.y_deriv L l).deriv, hn hl] at hl'
  rw [(B.y_deriv L r).deriv, hn hr] at hr'
  exact (pos_of_mul_pos_left hl' (sq_nonneg _)).not_gt
    (neg_of_mul_neg_left hr' (sq_nonneg _))

end Frame

/-- Any equilibrium surrounded by a periodic orbit has nonreal eigenvalues. -/
theorem enclosed_good {L : Loop F} {a : Plane}
    (ha : Surrounds (range L.z) a) (he : F.eval a = 0) : a ∈ F.good := by
  refine ⟨he, ?_⟩
  have hr (v : Plane) (hv : v ≠ 0) : F.rotation a v ≠ 0 := by
    obtain ⟨B, rfl⟩ := Frame.exists_frame v hv
    exact B.rotation_ne_zero ha he
  have hY : F.Y.dx a ≠ 0 := by
    simpa [Field.rotation, Poly.tangent] using hr (1, 0) (by simp)
  by_contra! hd
  let d := Real.sqrt (F.trace a ^ 2 - 4 * F.det a)
  have hd' : d^2 = F.trace a ^ 2 - 4 * F.det a := Real.sq_sqrt (sub_nonneg.mpr hd)
  let v : Plane := (F.X.dx a - F.Y.dy a + d, 2 * F.Y.dx a)
  have hv : v ≠ 0 := fun h => mul_ne_zero two_ne_zero hY (congrArg Prod.snd h)
  apply hr v hv
  calc
    _ = F.Y.dx a * (d^2 - (F.trace a ^ 2 - 4 * F.det a)) := by
      dsimp [v, Field.rotation, Poly.tangent, Field.trace, Field.det]
      ring
    _ = 0 := by rw [hd', sub_self, mul_zero]

/-- A real projective root exists even for a degenerate cubic. -/
theorem radial_frame (F : Field) : ∃ B : Frame, F.T B.v = 0 := by
  let f : ℝ → Plane := fun t => (t, 1 - t^2)
  have hf : Continuous (fun t => F.T (f t)) := by
    unfold Field.T Poly.eval f
    fun_prop
  have he : F.T (f (-1)) = -F.T (f 1) := by
    dsimp [f, Field.T, Field.quad, Poly.eval, Poly.quad]
    ring
  have h : ∃ t, F.T (f t) = 0 := by
    rcases le_total 0 (F.T (f 1)) with h | h
    · exact intermediate_value_univ (-1) 1 hf ⟨by linarith, h⟩
    · exact intermediate_value_univ 1 (-1) hf ⟨h, by linarith⟩
  obtain ⟨t, ht⟩ := h
  have hn : f t ≠ 0 := by
    intro h
    have ht : t = 0 := congrArg Prod.fst h
    simp [f, ht] at h
  obtain ⟨B, hB⟩ := Frame.exists_frame (f t) hn
  exact ⟨B, hB ▸ ht⟩

namespace Frame

variable (B : Frame)

def slope (F : Field) (c : ℝ) := F.rotation (B.point 0 c) B.v

theorem slope_cont (F : Field) : Continuous (B.slope F) := by
  unfold slope point Field.rotation Poly.tangent Poly.dx Poly.dy
  fun_prop

theorem slope_eq (h : F.T B.v = 0) (p : Plane) : B.slope F (B.y p) = F.rotation p B.v := by
  have hid (a c : ℝ) : F.rotation (B.point a c) B.v = B.slope F c + 2 * a * F.T B.v := by
    dsimp [slope, point, Field.rotation, Poly.tangent, Poly.dx, Poly.dy, Field.T,
      Field.quad, Poly.eval, Poly.quad]
    ring
  simpa [h] using (hid (B.x p) (B.y p)).symm

theorem normal_radial (h : F.T B.v = 0) (a c : ℝ) :
    B.y (F.eval (B.point a c)) = B.y (F.eval (B.point 0 c)) + B.slope F c * a := by
  simpa [slope, h] using B.normal F a 0 c

/-- In a radial frame the slope cannot vanish on the closed height projection. -/
theorem slope_ne (h : F.T B.v = 0) (L : Loop F) (t : ℝ) : B.slope F (B.y (L.z t)) ≠ 0 := by
  let c := B.y (L.z t)
  let u := fun s => B.y (L.z s)
  let d := B.y (F.eval (B.point 0 c))
  intro hz
  change B.slope F c = 0 at hz
  have hn (a : ℝ) : B.y (F.eval (B.point a c)) = d := by
    rw [B.normal_radial h, hz, zero_mul, add_zero]
  have hd : d ≠ 0 := fun hd => B.not_invariant L t fun a => (hn a).trans hd
  have hd' (s : ℝ) (hs : u s = c) : deriv u s = d := by
    have he := hn (B.x (L.z s))
    change B.y (L.z s) = c at hs
    rw [← hs, point_xy] at he
    exact (B.y_deriv L s).deriv.trans he
  have hlo : ∃ s, u s < c := by
    by_contra! ha
    have hm : IsLocalMin u t := Eventually.of_forall ha
    exact hd ((hd' t rfl).symm.trans hm.deriv_eq_zero)
  have hhi : ∃ s, c < u s := by
    by_contra! ha
    have hm : IsLocalMax u t := Eventually.of_forall ha
    exact hd ((hd' t rfl).symm.trans hm.deriv_eq_zero)
  obtain ⟨⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩ :=
    level_crossings (f := u) (B.y_cont.comp L.continuous) L.pos
      (fun s => congrArg B.y (L.per s)) hlo hhi
      (Or.inl fun s hs h' => (hd ((hd' s hs).symm.trans h')).elim)
  rw [hd' l hl] at hl'
  rw [hd' r hr] at hr'
  exact hl'.not_gt hr'

end Frame

/-- Two equilibria in the bounded complement would force opposite slope signs. -/
theorem enclosed_unique {L : Loop F} {a b : Plane}
    (ha : Surrounds (range L.z) a) (he : F.eval a = 0)
    (hb : Surrounds (range L.z) b) (hf : F.eval b = 0) : a = b := by
  by_contra h
  obtain ⟨B, hB⟩ := radial_frame F
  let f := fun t => B.slope F (B.y (L.z t))
  have hc : Continuous f := (B.slope_cont F).comp (B.y_cont.comp L.continuous)
  have ht {p : Plane} (hp : Surrounds (range L.z) p) : ∃ t, f t = F.rotation p B.v := by
    obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := B.surrounds_level hp
    obtain ⟨t, ht⟩ := intermediate_value_univ l r (B.y_cont.comp L.continuous) ⟨hl.le, hr.le⟩
    exact ⟨t, (congrArg (B.slope F) ht).trans (B.slope_eq hB p)⟩
  obtain ⟨s, hs⟩ := ht ha
  obtain ⟨t, ht⟩ := ht hb
  have hga := enclosed_good ha he
  have hgb := enclosed_good hb hf
  have hp : 0 < (F.Y.dx a * F.Y.dx b) * (f s * f t) := by
    rw [hs, ht, mul_mul_mul_comm]
    exact mul_pos (good_rotation hga B.nonzero) (good_rotation hgb B.nonzero)
  have hn := good_opposite hga hgb h
  have hst : f s * f t < 0 := neg_of_mul_pos_right hp hn.le
  have hz : ∃ u, f u = 0 := by
    rcases mul_neg_iff.mp hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact intermediate_value_univ t s hc ⟨ht.le, hs.le⟩
    · exact intermediate_value_univ s t hc ⟨hs.le, ht.le⟩
  obtain ⟨u, hu⟩ := hz
  exact B.slope_ne hB L u hu

end FourCycles
