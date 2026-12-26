module

public import FourCycles.Radial
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-!
# Existence of the mark (Lemma 2.1)

This argument uses the closed horizontal chords of the trajectory in a frame
with a radial direction. The zero-height-velocity curve joins the two extreme
turns. The acceleration has opposite signs at these endpoints and vanishes
at some intermediate height, giving an equilibrium. The union of the chords
is compact and relatively open off the orbit, so this equilibrium belongs to
a bounded component of the complement. No Jordan curve theorem is needed.
-/

namespace FourCycles

open Set Filter
open scoped Topology

namespace Frame

variable (B : Frame) {F : Field}

/-- The unique zero of the normal velocity along a horizontal line. -/
noncomputable def foot (F : Field) (c : ℝ) : Plane :=
  B.point (-B.y (F.eval (B.point 0 c)) / B.slope F c) c

@[simp] theorem foot_y (F : Field) (c : ℝ) : B.y (B.foot F c) = c := B.y_point _ _

theorem foot_normal (h : F.T B.v = 0) {c : ℝ} (hs : B.slope F c ≠ 0) :
    B.y (F.eval (B.foot F c)) = 0 := by
  unfold foot
  rw [B.normal_radial h, mul_div_cancel₀ _ hs, add_neg_cancel]

theorem normal_from_foot (h : F.T B.v = 0) {p : Plane} {c : ℝ} (hy : B.y p = c)
    (hs : B.slope F c ≠ 0) :
    B.y (F.eval p) = B.slope F c * (B.x p - B.x (B.foot F c)) := by
  rw [B.normal_eq F (hy.trans (B.foot_y F c).symm), B.foot_normal h hs, h,
    ← B.slope_eq h, foot_y, zero_mul, zero_add, add_zero]

theorem eq_foot (h : F.T B.v = 0) (L : Loop F) {t c : ℝ}
    (hy : B.y (L.z t) = c) (hd : B.y (F.eval (L.z t)) = 0) : L.z t = B.foot F c := by
  have hs := hy ▸ B.slope_ne h L t
  rw [B.normal_from_foot h hy hs] at hd
  exact B.point_eq (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hs))
    (hy.trans (B.foot_y F c).symm)

/-- Height acceleration where height velocity vanishes. -/
noncomputable def turnAccel (F : Field) (c : ℝ) : ℝ :=
  B.slope F c * B.x (F.eval (B.foot F c))

theorem accel_cont (F : Field) {c : ℝ} (hs : B.slope F c ≠ 0) :
    ContinuousAt (B.turnAccel F) c := by
  unfold turnAccel foot
  have hc := B.slope_cont F
  have hf := F.smooth.continuous
  have hx := B.x_cont
  have hy := B.y_cont
  unfold point
  fun_prop

theorem turn_acceleration (h : F.T B.v = 0) (L : Loop F) {t c : ℝ}
    (hy : B.y (L.z t) = c) (hd : B.y (F.eval (L.z t)) = 0) :
    deriv (deriv (fun s => B.y (L.z s))) t = B.turnAccel F c ∧ B.turnAccel F c ≠ 0 := by
  have hz := B.eq_foot h L hy hd
  have hx : B.x (F.eval (L.z t)) ≠ 0 := fun he => L.regular t (B.vanishes he hd)
  have hs : B.slope F c ≠ 0 := hy ▸ B.slope_ne h L t
  unfold turnAccel
  rw [← hz]
  refine ⟨?_, mul_ne_zero hs hx⟩
  let u := fun s => B.y (L.z s)
  let d := fun s => B.x (L.z s)
  let b := fun v => B.y (F.eval (B.point 0 v))
  have hb : Differentiable ℝ b := by unfold b y wedge Field.eval Poly.eval point; fun_prop
  have hs' : Differentiable ℝ (B.slope F) := by
    unfold slope point Field.rotation Poly.tangent Poly.dx Poly.dy
    fun_prop
  have heq : deriv u = fun s => b (u s) + B.slope F (u s) * d s := by
    funext s
    rw [(B.y_deriv L s).deriv]
    simpa only [d, u, b, point_xy] using B.normal_radial h (d s) (u s)
  have hu : HasDerivAt u 0 t := hd ▸ B.y_deriv L t
  have h' := ((hb _).hasDerivAt.comp t hu).add
    (((hs' _).hasDerivAt.comp t hu).mul (B.x_deriv L t))
  change deriv (deriv u) t = _
  rw [heq]
  simpa [Function.comp_def, u, hy] using! h'.deriv

private theorem local_min_second {u : ℝ → ℝ} {t : ℝ} (hc : ContinuousAt u t)
    (hm : IsLocalMin u t) : 0 ≤ deriv (deriv u) t := by
  by_contra! hd
  have hM := isLocalMax_of_deriv_deriv_neg hd hm.deriv_eq_zero hc
  have he : u =ᶠ[𝓝 t] fun _ => u t := by
    filter_upwards [hm, hM] with s hs hs'
    exact le_antisymm hs' hs
  rw [he.deriv.deriv_eq] at hd
  simp at hd

/-- The velocity in the tangent direction changes sign on the nullcline. -/
theorem projected_zero (h : F.T B.v = 0) (L : Loop F) :
    ∃ c, F.eval (B.foot F c) = 0 ∧
      (∃ s, B.y (L.z s) < c) ∧ (∃ s, c < B.y (L.z s)) := by
  let u := fun s => B.y (L.z s)
  have hc : Continuous u := B.y_cont.comp L.continuous
  obtain ⟨l, hl⟩ := Loop_min L _ B.y_cont
  obtain ⟨r, hr⟩ := Loop_max L _ B.y_cont
  have hmin : IsLocalMin u l := Eventually.of_forall hl
  have hmax : IsLocalMax u r := Eventually.of_forall hr
  obtain ⟨hl', hln⟩ := B.turn_acceleration h L rfl (hmin.hasDerivAt_eq_zero (B.y_deriv L l))
  obtain ⟨hr', hrn⟩ := B.turn_acceleration h L rfl (hmax.hasDerivAt_eq_zero (B.y_deriv L r))
  have hp : 0 < B.turnAccel F (u l) := by
    apply lt_of_le_of_ne _ hln.symm
    rw [← hl']
    exact local_min_second hc.continuousAt hmin
  have hn : B.turnAccel F (u r) < 0 := by
    apply lt_of_le_of_ne _ hrn
    rw [← hr']
    simpa using local_min_second hc.neg.continuousAt hmax.neg
  have hs (c : ℝ) (hm : c ∈ Icc (u l) (u r)) : B.slope F c ≠ 0 := by
    obtain ⟨t, rfl⟩ := intermediate_value_univ l r hc hm
    exact B.slope_ne h L t
  have ha : ContinuousOn (B.turnAccel F) (Icc (u l) (u r)) :=
    fun c hm => (B.accel_cont F (hs c hm)).continuousWithinAt
  obtain ⟨c, hm, he⟩ := intermediate_value_Icc' (hl r) ha ⟨hn.le, hp.le⟩
  refine ⟨c, B.vanishes ((mul_eq_zero.mp he).resolve_left (hs c hm))
    (B.foot_normal h (hs c hm)), ⟨l, hm.1.lt_of_ne ?_⟩, ⟨r, hm.2.lt_of_ne ?_⟩⟩
  · intro he'
    exact hp.ne' ((congrArg (B.turnAccel F) he').trans he)
  · intro he'
    exact hn.ne ((congrArg (B.turnAccel F) he'.symm).trans he)

/-- At every intermediate height there are transverse hits to both sides
of the nullcline. -/
theorem foot_straddled (h : F.T B.v = 0) (L : Loop F) {c : ℝ}
    (below : ∃ t, B.y (L.z t) < c) (above : ∃ t, c < B.y (L.z t)) :
    (∃ t, B.y (L.z t) = c ∧ B.x (L.z t) < B.x (B.foot F c)) ∧
    (∃ t, B.y (L.z t) = c ∧ B.x (B.foot F c) < B.x (L.z t)) := by
  let u := fun s => B.y (L.z s)
  have hc : Continuous u := B.y_cont.comp L.continuous
  have hs : (∀ t, u t = c → deriv u t = 0 → IsLocalMin u t) ∨
      (∀ t, u t = c → deriv u t = 0 → IsLocalMax u t) := by
    rcases le_total 0 (B.turnAccel F c) with hp | hn
    · left
      intro t ht hd
      obtain ⟨he, hne⟩ := B.turn_acceleration h L ht ((B.y_deriv L t).deriv.symm.trans hd)
      exact isLocalMin_of_deriv_deriv_pos (he.symm ▸ hp.lt_of_ne hne.symm) hd hc.continuousAt
    · right
      intro t ht hd
      obtain ⟨he, hne⟩ := B.turn_acceleration h L ht ((B.y_deriv L t).deriv.symm.trans hd)
      exact isLocalMax_of_deriv_deriv_neg (he.symm ▸ hn.lt_of_ne hne) hd hc.continuousAt
  obtain ⟨⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩ :=
    level_crossings hc L.pos (fun t => congrArg B.y (L.per t)) below above hs
  have hk : B.slope F c ≠ 0 := hl ▸ B.slope_ne h L l
  rw [(B.y_deriv L l).deriv, B.normal_from_foot h hl hk] at hl'
  rw [(B.y_deriv L r).deriv, B.normal_from_foot h hr hk] at hr'
  rcases mul_pos_iff.mp hl' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨r, hr, sub_neg.mp (neg_of_mul_neg_right hr' h₁.le)⟩, ⟨l, hl, sub_pos.mp h₂⟩⟩
  · exact ⟨⟨l, hl, sub_neg.mp h₂⟩, ⟨r, hr, sub_pos.mp (pos_of_mul_neg_right hr' h₁.le)⟩⟩


/-- The union of closed horizontal chords with both endpoints on the trajectory. -/
def chords (L : Loop F) : Set Plane :=
  {p | ∃ s t, B.y (L.z s) = B.y p ∧ B.y (L.z t) = B.y p ∧
    B.x (L.z s) ≤ B.x p ∧ B.x p ≤ B.x (L.z t)}

theorem chords_compact (L : Loop F) : IsCompact (B.chords L) := by
  obtain ⟨l, hl⟩ := Loop_min L _ B.x_cont
  obtain ⟨r, hr⟩ := Loop_max L _ B.x_cont
  let K := (range L.z ×ˢ range L.z) ×ˢ Icc (B.x (L.z l)) (B.x (L.z r))
  let D : Set ((Plane × Plane) × ℝ) :=
    {u | B.y u.1.1 = B.y u.1.2 ∧ B.x u.1.1 ≤ u.2 ∧ u.2 ≤ B.x u.1.2}
  let f : (Plane × Plane) × ℝ → Plane := fun u => B.point u.2 (B.y u.1.1)
  have hc : IsCompact K := (L.compact.prod L.compact).prod isCompact_Icc
  have hd : IsClosed D := by
    have h₁ : Continuous (fun u : (Plane × Plane) × ℝ => u.1.1) := continuous_fst.comp continuous_fst
    have h₂ : Continuous (fun u : (Plane × Plane) × ℝ => u.1.2) := continuous_snd.comp continuous_fst
    exact (isClosed_eq (B.y_cont.comp h₁) (B.y_cont.comp h₂)).inter
      ((isClosed_le (B.x_cont.comp h₁) continuous_snd).inter
        (isClosed_le continuous_snd (B.x_cont.comp h₂)))
  have hf : Continuous f := by unfold f point y wedge; fun_prop
  have he : B.chords L = f '' (K ∩ D) := by
    ext p
    constructor
    · rintro ⟨s, t, hs, ht, hs', ht'⟩
      exact ⟨((L.z s, L.z t), B.x p),
        ⟨⟨⟨mem_range_self s, mem_range_self t⟩, (hl s).trans hs', ht'.trans (hr t)⟩,
          hs.trans ht.symm, hs', ht'⟩, by simp [f, hs]⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨⟨⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩, _⟩, he, ha, hb⟩, rfl⟩
      exact ⟨s, t, by simp [f], by simpa [f] using he.symm, by simpa [f] using ha,
        by simpa [f] using hb⟩
  rw [he]
  exact (hc.inter_right hd).image hf

private theorem two_hits (h : F.T B.v = 0) (L : Loop F) {s t c : ℝ}
    (hs : B.y (L.z s) = c) (ht : B.y (L.z t) = c) (hne : L.z s ≠ L.z t) :
    (∃ u, B.y (L.z u) < c) ∧ (∃ u, c < B.y (L.z u)) := by
  have hz (hs' : B.y (F.eval (L.z s)) = 0) (ht' : B.y (F.eval (L.z t)) = 0) : False :=
    hne ((B.eq_foot h L hs hs').trans (B.eq_foot h L ht ht').symm)
  constructor
  · by_contra! hb
    have hm (u : ℝ) (hu : B.y (L.z u) = c) : IsLocalMin (fun t => B.y (L.z t)) u :=
      Eventually.of_forall fun v => hu.le.trans (hb v)
    exact hz ((hm s hs).hasDerivAt_eq_zero (B.y_deriv L s))
      ((hm t ht).hasDerivAt_eq_zero (B.y_deriv L t))
  · by_contra! hb
    have hm (u : ℝ) (hu : B.y (L.z u) = c) : IsLocalMax (fun t => B.y (L.z t)) u :=
      Eventually.of_forall fun v => (hb v).trans hu.ge
    exact hz ((hm s hs).hasDerivAt_eq_zero (B.y_deriv L s))
      ((hm t ht).hasDerivAt_eq_zero (B.y_deriv L t))

/-- A transverse hit continues at nearby heights. -/
private theorem continue_hit (L : Loop F) {t : ℝ} (hd : B.y (F.eval (L.z t)) ≠ 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    ∀ᶠ c in 𝓝 (B.y (L.z t)), ∃ s ∈ U, B.y (L.z s) = c := by
  have hf := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (x := t)
    (Eventually.of_forall (B.y_deriv L))
    (B.y_cont.comp (F.smooth.continuous.comp L.continuous)).continuousAt
  rw [← hf.map_nhds_eq hd]
  exact Filter.image_mem_map hU

/-- Points on closed chords away from the orbit are interior to the chord set. -/
theorem chords_interior (h : F.T B.v = 0) (L : Loop F) {p : Plane}
    (hp : p ∈ B.chords L) (hne : p ∉ range L.z) : p ∈ interior (B.chords L) := by
  obtain ⟨s, t, hs, ht, hs', ht'⟩ := hp
  have hsp : B.x (L.z s) < B.x p := hs'.lt_of_ne fun he => hne ⟨s, B.point_eq he hs⟩
  have hpt : B.x p < B.x (L.z t) := ht'.lt_of_ne fun he => hne ⟨t, B.point_eq he.symm ht⟩
  have hst : L.z s ≠ L.z t := fun he => (hsp.trans hpt).ne (congrArg B.x he)
  obtain ⟨hb, ha⟩ := B.two_hits h L hs ht hst
  obtain ⟨⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩ := B.foot_straddled h L hb ha
  have hleft : ∃ u, B.y (L.z u) = B.y p ∧ B.x (L.z u) < B.x p ∧
      B.y (F.eval (L.z u)) ≠ 0 := by
    by_cases hd : B.y (F.eval (L.z s)) = 0
    · rw [B.eq_foot h L hs hd] at hsp
      exact ⟨l, hl, hl'.trans hsp, fun hu => hl'.ne (congrArg B.x (B.eq_foot h L hl hu))⟩
    · exact ⟨s, hs, hsp, hd⟩
  have hright : ∃ u, B.y (L.z u) = B.y p ∧ B.x p < B.x (L.z u) ∧
      B.y (F.eval (L.z u)) ≠ 0 := by
    by_cases hd : B.y (F.eval (L.z t)) = 0
    · rw [B.eq_foot h L ht hd] at hpt
      exact ⟨r, hr, hpt.trans hr', fun hu => hr'.ne' (congrArg B.x (B.eq_foot h L hr hu))⟩
    · exact ⟨t, ht, hpt, hd⟩
  obtain ⟨a, ha, ha', hda⟩ := hleft
  obtain ⟨b, hb, hb', hdb⟩ := hright
  obtain ⟨m, hm, hm'⟩ := exists_between ha'
  obtain ⟨n, hn, hn'⟩ := exists_between hb'
  have hmc := B.continue_hit L hda
    ((B.x_cont.comp L.continuous).continuousAt.eventually_lt continuousAt_const hm)
  have hnc := B.continue_hit L hdb
    (continuousAt_const.eventually_lt (B.x_cont.comp L.continuous).continuousAt hn')
  rw [ha] at hmc
  rw [hb] at hnc
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [B.y_cont.continuousAt.eventually hmc, B.y_cont.continuousAt.eventually hnc,
    continuousAt_const.eventually_lt B.x_cont.continuousAt hm',
    B.x_cont.continuousAt.eventually_lt continuousAt_const hn] with q hl hr hm hn
  obtain ⟨s, hs, hs'⟩ := hl
  obtain ⟨t, ht, ht'⟩ := hr
  exact ⟨s, t, hs', ht', (hs.trans hm).le, (hn.trans ht).le⟩

theorem chords_surrounds (h : F.T B.v = 0) (L : Loop F) {p : Plane}
    (hp : p ∈ B.chords L) (hne : p ∉ range L.z) : Surrounds (range L.z) p := by
  let C := connectedComponentIn (range L.z)ᶜ p
  have hc : C ⊆ interior (B.chords L) ∪ (B.chords L)ᶜ := by
    intro q hq
    by_cases he : q ∈ B.chords L
    · exact Or.inl (B.chords_interior h L he (connectedComponentIn_subset _ _ hq))
    · exact Or.inr he
  have hs : C ⊆ interior (B.chords L) :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
      (B.chords_compact L).isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
      hc ⟨p, mem_connectedComponentIn hne, B.chords_interior h L hp hne⟩
  exact ⟨hne, (B.chords_compact L).isBounded.subset (hs.trans interior_subset)⟩

end Frame

theorem Loop.encloses {F : Field} (L : Loop F) :
    ∃ a, F.eval a = 0 ∧ Surrounds (range L.z) a := by
  obtain ⟨B, hB⟩ := radial_frame F
  obtain ⟨c, he, hlo, hhi⟩ := B.projected_zero hB L
  obtain ⟨⟨s, hs, hs'⟩, ⟨t, ht, ht'⟩⟩ := B.foot_straddled hB L hlo hhi
  have hne : B.foot F c ∉ range L.z := by
    rintro ⟨u, hu⟩
    exact L.regular u (hu ▸ he)
  refine ⟨B.foot F c, he, B.chords_surrounds hB L ?_ hne⟩
  exact ⟨s, t, hs.trans (B.foot_y F c).symm, ht.trans (B.foot_y F c).symm, hs'.le, ht'.le⟩

/-- The mark assertion of Lemma 2.1 for every nonconstant periodic orbit. -/
theorem periodic_orbit_mark {F : Field} {Γ : Orbit} (hΓ : F.PeriodicOrbit Γ) :
    ∃ a ∈ F.good, Surrounds Γ a ∧ ∀ b, F.eval b = 0 → Surrounds Γ b → b = a := by
  obtain ⟨z, hz, hm, ⟨T, ht, hp⟩, rfl⟩ := hΓ
  let L : Loop F := ⟨z, hz, hm, T, ht, hp⟩
  obtain ⟨a, he, ha⟩ := L.encloses
  exact ⟨a, enclosed_good ha he, ha, fun b hb hs => enclosed_unique (L := L) hs hb ha he⟩

theorem disk_marks (F : Field) : DiskMarks F := fun _ hΓ => periodic_orbit_mark hΓ.1

end FourCycles
