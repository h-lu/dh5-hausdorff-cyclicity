module

public import Mathlib.Analysis.ODE.ExistUnique
public import FourCycles.Geometry
public import FourCycles.Orbits
public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

/-!
# Periodic projections (Lemma 2.1)

We use the components of a periodic trajectory in an oriented frame of
determinant one. A height level strictly between the extreme heights is
crossed in both senses if all stationary contacts there are of one type.
-/

namespace FourCycles

open Set Filter
open scoped Topology

/-- A nonconstant periodic trajectory, retaining its time parametrization. -/
structure Loop (F : Field) where
  z : ℝ → Plane
  ode : F.Solution z
  moves : ∃ s t, z s ≠ z t
  T : ℝ
  pos : 0 < T
  per : Function.Periodic z T

variable {F : Field}

theorem Loop.continuous (L : Loop F) : Continuous L.z :=
  continuous_iff_continuousAt.mpr fun t => (L.ode t).continuousAt

theorem Loop.compact (L : Loop F) : IsCompact (range L.z) := by
  rw [← L.per.image_Icc L.pos 0]
  exact isCompact_Icc.image L.continuous

theorem Field.smooth (F : Field) : ContDiff ℝ 1 F.eval := by
  unfold Field.eval Poly.eval
  fun_prop

/-- An equilibrium cannot occur on a nonconstant periodic trajectory. -/
theorem Loop.regular (L : Loop F) (t : ℝ) : F.eval (L.z t) ≠ 0 := by
  intro hz
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    L.compact F.smooth.locallyLipschitz.locallyLipschitzOn
  have heq : L.z = fun _ => L.z t := by
    apply ODE_solution_unique_univ (t₀ := t) (g := fun _ => L.z t) (v := fun _ => F.eval)
      (s := fun _ => range L.z) (fun _ => hK)
      (fun u => ⟨L.ode u, mem_range_self u⟩) _ rfl
    exact fun u => ⟨by simpa only [hz] using hasDerivAt_const u (L.z t), mem_range_self t⟩
  obtain ⟨s, u, h⟩ := L.moves
  exact h ((congrFun heq s).trans (congrFun heq u).symm)

structure Frame where
  v : Plane
  w : Plane
  det : wedge v w = 1

namespace Frame

def x (B : Frame) (p : Plane) : ℝ := wedge p B.w
def y (B : Frame) (p : Plane) : ℝ := wedge B.v p
def point (B : Frame) (a b : ℝ) : Plane :=
  (a * B.v.1 + b * B.w.1, a * B.v.2 + b * B.w.2)

theorem exists_frame (v : Plane) (hv : v ≠ 0) : ∃ B : Frame, B.v = v := by
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun he => hv (Prod.ext h he)
    exact ⟨⟨v, (-v.2⁻¹, 0), by simp [wedge, h']⟩, rfl⟩
  exact ⟨⟨v, (0, v.1⁻¹), by simp [wedge, h]⟩, rfl⟩

variable (B : Frame)

theorem nonzero : B.v ≠ 0 := by
  intro he
  have hd := B.det
  simp [wedge, he] at hd

@[simp] theorem x_point (a b : ℝ) : B.x (B.point a b) = a := by
  calc
    _ = a * wedge B.v B.w := by unfold x point wedge; ring
    _ = a := by rw [B.det, mul_one]

@[simp] theorem y_point (a b : ℝ) : B.y (B.point a b) = b := by
  calc
    _ = b * wedge B.v B.w := by unfold y point wedge; ring
    _ = b := by rw [B.det, mul_one]

@[simp] theorem point_xy (p : Plane) : B.point (B.x p) (B.y p) = p := by
  have hid : B.point (B.x p) (B.y p) = (p.1 * wedge B.v B.w, p.2 * wedge B.v B.w) := by
    apply Prod.ext <;> unfold x y point wedge <;> ring
  simp [hid, B.det]

theorem point_eq {p q : Plane} (hx : B.x p = B.x q) (hy : B.y p = B.y q) : p = q := by
  rw [← B.point_xy p, hx, hy, B.point_xy]

theorem vanishes {p : Plane} (hx : B.x p = 0) (hy : B.y p = 0) : p = 0 :=
  B.point_eq (by simpa [x, wedge] using hx) (by simpa [y, wedge] using hy)

theorem x_cont : Continuous B.x := by unfold x wedge; fun_prop
theorem y_cont : Continuous B.y := by unfold y wedge; fun_prop

/-- Height velocity along a horizontal line. -/
theorem normal (F : Field) (a b c : ℝ) :
    B.y (F.eval (B.point a c)) = B.y (F.eval (B.point b c)) +
      F.rotation (B.point b c) B.v * (a - b) + F.T B.v * (a - b)^2 := by
  dsimp [y, point, wedge, Field.eval, Poly.eval, Field.rotation, Poly.tangent, Poly.dx,
    Poly.dy, Field.T, Field.quad, Poly.quad]
  ring

theorem normal_eq (F : Field) {p q : Plane} (h : B.y p = B.y q) :
    B.y (F.eval p) = B.y (F.eval q) +
      F.rotation q B.v * (B.x p - B.x q) + F.T B.v * (B.x p - B.x q)^2 := by
  have hid := B.normal F (B.x p) (B.x q) (B.y q)
  rw [B.point_xy q, ← h, B.point_xy] at hid
  exact hid

theorem x_deriv (L : Loop F) (t : ℝ) :
    HasDerivAt (fun s => B.x (L.z s)) (B.x (F.eval (L.z t))) t := by
  have hf : HasDerivAt (fun s => (L.z s).1) (F.eval (L.z t)).1 t := (L.ode t).fst
  have hg : HasDerivAt (fun s => (L.z s).2) (F.eval (L.z t)).2 t := (L.ode t).snd
  exact (hf.mul_const _).sub (hg.mul_const _)

theorem y_deriv (L : Loop F) (t : ℝ) :
    HasDerivAt (fun s => B.y (L.z s)) (B.y (F.eval (L.z t))) t := by
  have hf : HasDerivAt (fun s => (L.z s).1) (F.eval (L.z t)).1 t := (L.ode t).fst
  have hg : HasDerivAt (fun s => (L.z s).2) (F.eval (L.z t)).2 t := (L.ode t).snd
  exact (hg.const_mul _).sub (hf.const_mul _)

theorem Loop_min (L : Loop F) (f : Plane → ℝ) (hf : Continuous f) :
    ∃ t, ∀ s, f (L.z t) ≤ f (L.z s) := by
  obtain ⟨_, ⟨t, rfl⟩, h⟩ := L.compact.exists_isMinOn (range_nonempty L.z) hf.continuousOn
  exact ⟨t, fun s => h (mem_range_self s)⟩

theorem Loop_max (L : Loop F) (f : Plane → ℝ) (hf : Continuous f) :
    ∃ t, ∀ s, f (L.z s) ≤ f (L.z t) := by
  obtain ⟨_, ⟨t, rfl⟩, h⟩ := L.compact.exists_isMaxOn (range_nonempty L.z) hf.continuousOn
  exact ⟨t, fun s => h (mem_range_self s)⟩

theorem nonconstant (L : Loop F) (c : ℝ) : ¬ ∀ s, B.y (L.z s) = c := by
  intro hy
  obtain ⟨t, ht⟩ := Loop_min L B.x B.x_cont
  have hx' : IsLocalMin (fun s => B.x (L.z s)) t := Eventually.of_forall ht
  have hy' : IsLocalMin (fun s => B.y (L.z s)) t :=
    Eventually.of_forall (fun s => le_of_eq ((hy t).trans (hy s).symm))
  exact L.regular t (B.vanishes (hx'.hasDerivAt_eq_zero (B.x_deriv L t))
    (hy'.hasDerivAt_eq_zero (B.y_deriv L t)))

/-- A horizontal line of zero normal velocity is never reached. -/
theorem not_invariant (L : Loop F) (t : ℝ) :
    ¬ ∀ a : ℝ, B.y (F.eval (B.point a (B.y (L.z t)))) = 0 := by
  intro h
  let u : ℝ → ℝ := fun s => B.y (L.z s)
  let d : ℝ → ℝ := fun s => B.x (L.z s)
  let N : Plane → ℝ := fun p => B.y (F.eval (B.point p.1 p.2))
  have hn : ContDiff ℝ 1 N := by
    unfold N y wedge Field.eval Poly.eval point
    fun_prop
  have hc : IsCompact (range d ×ˢ range u) := by
    change IsCompact (range (B.x ∘ L.z) ×ˢ range (B.y ∘ L.z))
    rw [range_comp, range_comp]
    exact (L.compact.image B.x_cont).prod (L.compact.image B.y_cont)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hc hn.locallyLipschitz.locallyLipschitzOn
  have hl (s : ℝ) : LipschitzOnWith K (fun b => N (d s, b)) (range u) := by
    intro a ha b hb
    simpa [Prod.edist_eq] using
      hK (x := (d s, a)) (y := (d s, b)) ⟨mem_range_self s, ha⟩ ⟨mem_range_self s, hb⟩
  have heq : u = fun _ => u t := by
    apply ODE_solution_unique_univ (t₀ := t) (f := u) (g := fun _ => u t) hl _ _ rfl
    · intro s
      exact ⟨by simpa [N, d, u] using B.y_deriv L s, mem_range_self s⟩
    · intro s
      exact ⟨by simpa [N, u, h] using hasDerivAt_const s (u t), mem_range_self t⟩
  exact B.nonconstant L (u t) (congrFun heq)

end Frame


/-- At a level with only minima as stationary contacts, start below that level.
The first and last hits during a period are both transverse. -/
private theorem crossings_min {f : ℝ → ℝ} {T c : ℝ} (hf : Continuous f)
    (hT : 0 < T) (per : Function.Periodic f T)
    (hit : ∃ s, f s = c) (below : ∃ t, f t < c)
    (hmin : ∀ t, f t = c → deriv f t = 0 → IsLocalMin f t) :
    (∃ t, f t = c ∧ 0 < deriv f t) ∧ (∃ t, f t = c ∧ deriv f t < 0) := by
  obtain ⟨a, ha⟩ := below
  let S := Icc a (a + T) ∩ f ⁻¹' {c}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hn : S.Nonempty := by
    obtain ⟨s, hs⟩ := hit
    obtain ⟨t, ht, ht'⟩ := per.exists_mem_Ioc hT s a
    exact ⟨t, ⟨ht.1.le, ht.2⟩, ht'.symm.trans hs⟩
  have hb : f (a + T) < c := by rw [per]; exact ha
  constructor
  · obtain ⟨u, ⟨hau, hu⟩, hu'⟩ := hc.exists_isLeast hn
    change f u = c at hu
    have hau' : a < u := hau.1.lt_of_ne fun he => by rw [he, hu] at ha; exact lt_irrefl c ha
    have hleft : ∀ᶠ t in 𝓝[<] u, f t < c := by
      filter_upwards [Ioo_mem_nhdsLT hau'] with t ht
      by_contra! h
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht.1.le hf.continuousOn ⟨ha.le, h⟩
      exact (not_le_of_gt (hs.2.trans_lt ht.2)) (hu' ⟨⟨hs.1, hs.2.trans (ht.2.le.trans hau.2)⟩, hs'⟩)
    refine ⟨u, hu, ?_⟩
    rcases lt_trichotomy (deriv f u) 0 with h | h | h
    · have he := eventually_nhdsWithin_sign_eq_of_deriv_neg
        (f := fun x => f x - c) (x₀ := u) (by simpa using h) (sub_eq_zero.mpr hu)
      obtain ⟨t, ht, ht', he⟩ := (hleft.and (eventually_mem_nhdsWithin.and
        (he.filter_mono nhdsWithin_le_nhds))).exists
      rw [sign_neg (sub_neg.mpr ht), sign_pos (sub_pos.mpr ht')] at he
      contradiction
    · have hm : ∀ᶠ t in 𝓝 u, f u ≤ f t := hmin u hu h
      obtain ⟨t, hl, hr⟩ := (hleft.and (hm.filter_mono nhdsWithin_le_nhds)).exists
      linarith only [hl, hr, hu]
    · exact h
  · obtain ⟨u, ⟨hau, hu⟩, hu'⟩ := hc.exists_isGreatest hn
    change f u = c at hu
    have hub : u < a + T := hau.2.lt_of_ne fun he => by rw [← he, hu] at hb; exact lt_irrefl c hb
    have hright : ∀ᶠ t in 𝓝[>] u, f t < c := by
      filter_upwards [Ioo_mem_nhdsGT hub] with t ht
      by_contra! h
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' ht.2.le hf.continuousOn ⟨hb.le, h⟩
      exact (not_le_of_gt (ht.1.trans_le hs.1)) (hu' ⟨⟨(hau.1.trans ht.1.le).trans hs.1, hs.2⟩, hs'⟩)
    refine ⟨u, hu, ?_⟩
    rcases lt_trichotomy (deriv f u) 0 with h | h | h
    · exact h
    · have hm : ∀ᶠ t in 𝓝 u, f u ≤ f t := hmin u hu h
      obtain ⟨t, hl, hr⟩ := (hright.and (hm.filter_mono nhdsWithin_le_nhds)).exists
      linarith only [hl, hr, hu]
    · have he := eventually_nhdsWithin_sign_eq_of_deriv_pos
        (f := fun x => f x - c) (x₀ := u) (by simpa using h) (sub_eq_zero.mpr hu)
      obtain ⟨t, ht, ht', he⟩ := (hright.and (eventually_mem_nhdsWithin.and
        (he.filter_mono nhdsWithin_le_nhds))).exists
      rw [sign_neg (sub_neg.mpr ht), sign_pos (sub_pos.mpr ht')] at he
      contradiction

/-- Either all stationary contacts are minima, or all are maxima. -/
theorem level_crossings {f : ℝ → ℝ} {T c : ℝ} (hf : Continuous f)
    (hT : 0 < T) (per : Function.Periodic f T)
    (below : ∃ t, f t < c) (above : ∃ t, c < f t)
    (hs : (∀ t, f t = c → deriv f t = 0 → IsLocalMin f t) ∨
      (∀ t, f t = c → deriv f t = 0 → IsLocalMax f t)) :
    (∃ t, f t = c ∧ 0 < deriv f t) ∧ (∃ t, f t = c ∧ deriv f t < 0) := by
  obtain ⟨a, ha⟩ := below
  obtain ⟨b, hb⟩ := above
  obtain ⟨s, hs'⟩ := intermediate_value_univ a b hf ⟨ha.le, hb.le⟩
  rcases hs with hs | hs
  · exact crossings_min hf hT per ⟨s, hs'⟩ ⟨a, ha⟩ hs
  have h := crossings_min (f := fun t => -f t) (c := -c) hf.neg hT
    (fun t => congrArg Neg.neg (per t)) ⟨s, congrArg Neg.neg hs'⟩ ⟨b, neg_lt_neg hb⟩
    (fun t ht hd => (hs t (neg_inj.mp ht) (by simpa using hd)).neg)
  simpa using And.intro h.2 h.1

end FourCycles
