module

public import FourCycles.MarkPersistence
public import FourCycles.Peaks
public import FourCycles.Degenerate
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Strict polar rotation on the chord set (Lemma 2.1)

At the mark the rotation of the linearization is definite. Along a
ray the angular velocity is affine in radial scale. If it were to
reverse anywhere in the chord set, a last point on the ray would have
reversed rotation. At such a point the ray extends farther into the
chords, by transversality and the sign of the normal slope. A zero of
angular velocity at an orbit point is simple and thus also impossible.
-/

namespace FourCycles

noncomputable section

open Set Filter
open scoped Topology

variable {F : Field}

def Field.angular (F : Field) (m z : Plane) := F.Y.dx m * wedge (z - m) (F.eval z)

namespace Frame

variable (B : Frame)

theorem x_ray (a z : Plane) (r : ℝ) :
    B.x (a + r • z) = B.x a + r * B.x z := by dsimp [x, wedge]; ring

theorem y_ray (a z : Plane) (r : ℝ) :
    B.y (a + r • z) = B.y a + r * B.y z := by dsimp [y, wedge]; ring

theorem x_sub (a z : Plane) : B.x (a - z) = B.x a - B.x z := by dsimp [x, wedge]; ring

theorem y_sub (a z : Plane) : B.y (a - z) = B.y a - B.y z := by dsimp [y, wedge]; ring

theorem wedge_eq (u v : Plane) : wedge u v = B.x u * B.y v - B.y u * B.x v := by
  calc
    _ = wedge u v * wedge B.v B.w := by rw [B.det, mul_one]
    _ = _ := by dsimp [x, y, wedge]; ring

theorem foot_cont {c : ℝ} (hs : B.slope F c ≠ 0) : ContinuousAt (B.foot F) c := by
  have h := B.slope_cont F
  have hf := F.smooth.continuous
  have hy := B.y_cont
  unfold foot point
  fun_prop

variable {B} {L : Loop F} (s : B.Span L)

theorem Span.represent (t : ℝ) : ∃ u ∈ Ioc s.a s.c, L.z u = L.z t := by
  obtain ⟨u,hu,he⟩ := s.periodic.exists_mem_Ioc (sub_pos.mpr (s.ab.trans s.bc)) t s.a
  exact ⟨u, by simpa using hu, he.symm⟩

theorem Span.extreme {t : ℝ} (ht : B.y (F.eval (L.z t)) = 0) :
    L.z t = L.z s.a ∨ L.z t = L.z s.b := by
  obtain ⟨u,hu,he⟩ := s.represent t
  rw [← he] at ht ⊢
  rcases hu.2.eq_or_lt with h | h
  · exact Or.inl (h ▸ s.closed)
  rcases lt_trichotomy u s.b with h' | h' | h'
  · exact ((s.up u ⟨hu.1,h'⟩).ne' ht).elim
  · exact Or.inr (congrArg L.z h')
  · exact ((s.down u ⟨h',h⟩).ne ht).elim

theorem Span.mark_bounds {m : Plane} (hm : Surrounds (range L.z) m) :
    B.y m ∈ Ioo (B.y (L.z s.a)) (B.y (L.z s.b)) := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := B.surrounds_level hm
  exact ⟨(s.lo l).trans_lt hl, hr.trans_le (s.hi r)⟩

theorem slope_aligned (B : Frame) (h : F.T B.v = 0) (L : Loop F) {m : Plane}
    (hm : Surrounds (range L.z) m) (he : F.eval m = 0) (t : ℝ) :
    0 < F.Y.dx m * B.slope F (B.y (L.z t)) := by
  rw [B.slope_eq h]
  exact rotation_aligned ⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩ hm he B h (mem_range_self t)

private theorem sign_trans {a b c : ℝ} (h : 0 < a*b) (h' : 0 < b*c) : 0 < a*c := by
  have hp := mul_pos h h'
  rw [show a*b*(b*c) = a*c*b^2 by ring] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

theorem turn_angular (B : Frame) (h : F.T B.v = 0) (L : Loop F) {m : Plane}
    (hm : Surrounds (range L.z) m) (he : F.eval m = 0) {t : ℝ}
    (ht : B.y (F.eval (L.z t)) = 0) : 0 < F.angular m (L.z t) := by
  obtain ⟨s⟩ := B.nonempty_span L h
  obtain ⟨hl,hr⟩ := s.mark_bounds hm
  have hu : 0 < -(B.y (L.z t) - B.y m) * B.turnAccel F (B.y (L.z t)) := by
    rcases s.extreme ht with h' | h'
    · rw [h']
      exact mul_pos (neg_pos.mpr (sub_neg.mpr hl)) (s.bottom_force h)
    · rw [h']
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr hr)) (s.top_force h)
  rw [turnAccel, ← B.eq_foot h L rfl ht] at hu
  have hv := sign_trans (B.slope_aligned h L hm he t)
    (show 0 < B.slope F (B.y (L.z t)) * (-(B.y (L.z t) - B.y m) * B.x (F.eval (L.z t))) by
      rwa [mul_left_comm])
  rw [Field.angular, B.wedge_eq, ht, mul_zero, zero_sub, B.y_sub]
  simpa only [neg_mul] using hv

theorem level_angular (B : Frame) (h : F.T B.v = 0) (L : Loop F) {m : Plane}
    (hm : Surrounds (range L.z) m) (he : F.eval m = 0) {t : ℝ}
    (ht : B.y (L.z t) = B.y m) : 0 < F.angular m (L.z t) := by
  have hx : B.x (L.z t) ≠ B.x m := fun h' => hm.1 ⟨t, B.point_eq h' ht⟩
  have hn := B.normal_eq F ht
  rw [h, he, show B.y 0 = 0 by simp [y, wedge], zero_add, zero_mul, add_zero] at hn
  rw [Field.angular, B.wedge_eq, B.y_sub, ht, sub_self, zero_mul, sub_zero, B.x_sub, hn]
  have hv := mul_pos (good_rotation (enclosed_good hm he) B.nonzero) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  linarith only [hv]

/-- Points between a hit and the nullcline lie in the chord set. -/
theorem toward_foot (B : Frame) (h : F.T B.v = 0) (L : Loop F) {p : Plane} {t : ℝ}
    (hy : B.y (L.z t) = B.y p)
    (hx : 0 < (B.x (L.z t) - B.x p) * (B.x p - B.x (B.foot F (B.y p)))) : p ∈ B.chords L := by
  have hv : B.y (F.eval (L.z t)) ≠ 0 := by
    intro he
    rw [B.eq_foot h L hy he] at hx
    nlinarith only [hx, sq_nonneg (B.x p - B.x (B.foot F (B.y p)))]
  have hl : ∃ u, B.y (L.z u) < B.y p := by
    by_contra! hn
    have hm : IsLocalMin (fun u => B.y (L.z u)) t := Eventually.of_forall fun u => hy.le.trans (hn u)
    exact hv (hm.hasDerivAt_eq_zero (B.y_deriv L t))
  have hr : ∃ u, B.y p < B.y (L.z u) := by
    by_contra! hn
    have hm : IsLocalMax (fun u => B.y (L.z u)) t := Eventually.of_forall fun u => (hn u).trans hy.ge
    exact hv (hm.hasDerivAt_eq_zero (B.y_deriv L t))
  obtain ⟨⟨l,hl,hl'⟩,⟨r,hr,hr'⟩⟩ := B.foot_straddled h L hl hr
  rcases mul_pos_iff.mp hx with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨l,t,hl,hy,(hl'.trans (sub_pos.mp h₂)).le,(sub_pos.mp h₁).le⟩
  · exact ⟨t,r,hy,hr,(sub_neg.mp h₁).le,((sub_neg.mp h₂).trans hr').le⟩

private theorem same_direction {g q : ℝ → ℝ} {t u v : ℝ}
    (hg : HasDerivAt g u t) (hq : HasDerivAt q v t) (h : 0 < u*v)
    {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝 t, P s) :
    ∃ s, P s ∧ g t < g s ∧ q t < q s := by
  have pos (f : ℝ → ℝ) (hv : 0 < deriv f t) : ∀ᶠ s in 𝓝[>] t, f t < f s := by
    have he := eventually_nhdsWithin_sign_eq_of_deriv_pos
      (f := fun x => f x - f t) (x₀ := t) (by simpa using hv) (sub_self _)
    filter_upwards [eventually_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with s hs he
    exact sub_pos.mp (sign_eq_one_iff.mp (he.trans (sign_pos (sub_pos.mpr hs))))
  have neg (f : ℝ → ℝ) (hv : deriv f t < 0) : ∀ᶠ s in 𝓝[<] t, f t < f s := by
    have he := eventually_nhdsWithin_sign_eq_of_deriv_neg
      (f := fun x => f x - f t) (x₀ := t) (by simpa using hv) (sub_self _)
    filter_upwards [eventually_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with s hs he
    exact sub_pos.mp (sign_eq_one_iff.mp (he.trans (sign_pos (sub_pos.mpr hs))))
  rw [← hg.deriv, ← hq.deriv] at h
  rcases mul_pos_iff.mp h with ⟨hg,hq⟩ | ⟨hg,hq⟩
  · exact ((hp.filter_mono nhdsWithin_le_nhds).and ((pos g hg).and (pos q hq))).exists
  · exact ((hp.filter_mono nhdsWithin_le_nhds).and ((neg g hg).and (neg q hq))).exists

/-- At a reversed hit the ray extends beyond the hit inside the chord set. -/
theorem extend_reversed (B : Frame) (h : F.T B.v = 0) (L : Loop F) {m : Plane}
    (hm : Surrounds (range L.z) m) (he : F.eval m = 0) {t : ℝ}
    (ht : F.angular m (L.z t) < 0) : ∃ r : ℝ, 1 < r ∧ m + r • (L.z t - m) ∈ B.chords L := by
  let z := L.z t
  let v := z - m
  let x := B.x v
  let y := B.y v
  let d := B.x z - B.x (B.foot F (B.y z))
  have hn : y ≠ 0 := by
    rw [show y = B.y z - B.y m from B.y_sub _ _]
    exact sub_ne_zero.mpr fun h' => (B.level_angular h L hm he h').not_gt ht
  have hv : B.y (F.eval z) ≠ 0 := fun h' => (B.turn_angular h L hm he h').not_gt ht
  have hs := B.slope_ne h L t
  have hi : B.y (F.eval z) = B.slope F (B.y z) * d := B.normal_from_foot h rfl hs
  have hd := right_ne_zero_of_mul (hi.symm.trans_ne hv)
  let r := fun s => (B.y (L.z s) - B.y m)/y
  let p := fun s => m + r s • v
  let q := fun s => (B.x (L.z s) - (B.x m + r s*x))*d
  have hr : r t = 1 := by unfold r; rw [← B.y_sub]; exact div_self hn
  have hp : p t = z := by simp [p, hr, v]
  have hq : q t = 0 := by unfold q; rw [← B.x_ray, show m + r t • v = z from hp, sub_self, zero_mul]
  have hd₁ : HasDerivAt r (B.y (F.eval z)/y) t := ((B.y_deriv L t).sub_const _).div_const _
  have hd₂ : HasDerivAt q ((B.x (F.eval z) - (B.y (F.eval z)/y)*x)*d) t :=
    ((B.x_deriv L t).sub ((hd₁.mul_const x).const_add (B.x m))).mul_const d
  have hrot : 0 < B.slope F (B.y z) * (-wedge v (F.eval z)) := by
    apply sign_trans (a := B.slope F (B.y z)) (b := F.Y.dx m)
    · rw [mul_comm]; exact B.slope_aligned h L hm he t
    · rw [mul_neg]; exact neg_pos.mpr ht
  have hdir : 0 < (B.y (F.eval z)/y) * ((B.x (F.eval z) - (B.y (F.eval z)/y)*x)*d) := by
    have hh : (B.y (F.eval z)/y) * ((B.x (F.eval z) - (B.y (F.eval z)/y)*x)*d) =
        B.slope F (B.y z) * (-wedge v (F.eval z)) * d^2 / y^2 := by
      rw [B.wedge_eq, hi]
      change _ = B.slope F (B.y z) * -(x * (B.slope F (B.y z)*d) - y * B.x (F.eval z)) * d^2 / y^2
      field_simp
      ring
    rw [hh]
    exact div_pos (mul_pos hrot (sq_pos_of_ne_zero hd)) (sq_pos_of_ne_zero hn)
  have hnear : ∀ᶠ s in 𝓝 t, 0 < d * (B.x (p s) - B.x (B.foot F (B.y (L.z s)))) := by
    have hp' : ContinuousAt p t := continuousAt_const.add (hd₁.continuousAt.smul continuousAt_const)
    have hf : ContinuousAt (fun s => B.foot F (B.y (L.z s))) t :=
      (B.foot_cont hs).comp (f := fun s => B.y (L.z s)) (B.y_cont.comp L.continuous).continuousAt
    have hf' : ContinuousAt (fun s => d * (B.x (p s) - B.x (B.foot F (B.y (L.z s))))) t :=
      continuousAt_const.mul ((B.x_cont.continuousAt.comp hp').sub (B.x_cont.continuousAt.comp hf))
    apply continuousAt_const.eventually_lt hf'
    change 0 < d * (B.x (p t) - B.x (B.foot F (B.y (L.z t))))
    rw [hp]
    exact mul_self_pos.mpr hd
  obtain ⟨s,hnear,hrs,hqs⟩ := same_direction hd₁ hd₂ hdir hnear
  rw [hr] at hrs
  rw [hq] at hqs
  refine ⟨r s, hrs, ?_⟩
  have hy : B.y (L.z s) = B.y (p s) := by
    rw [show B.y (p s) = B.y m + r s * y from B.y_ray _ _ _]
    unfold r
    rw [div_mul_cancel₀ _ hn, add_sub_cancel]
  apply B.toward_foot h L hy
  have heq : B.x (p s) = B.x m + r s*x := B.x_ray _ _ _
  change 0 < (B.x (L.z s) - (B.x m + r s*x))*d at hqs
  rw [← heq] at hqs
  rw [hy] at hnear
  exact sign_trans hqs hnear

end Frame

theorem angular_ray {m : Plane} (hm : F.eval m = 0) (v : Plane) (r : ℝ) :
    F.angular m (m + r • v) = r^2 * (F.Y.dx m * F.rotation m v + r * (F.Y.dx m * F.T v)) := by
  have hx : F.X.eval m = 0 := congrArg Prod.fst hm
  have hy : F.Y.eval m = 0 := congrArg Prod.snd hm
  simp only [Field.angular, Field.eval, Poly.expansion, hx, hy, zero_add,
    add_sub_cancel_left, Field.T, Field.rotation, wedge]
  dsimp [Field.quad]
  ring

private theorem angular_further {m z : Plane} (hm : m ∈ F.good) (hz : z ≠ m)
    (ha : F.angular m z ≤ 0) {r : ℝ} (hr : 1 < r) :
    F.angular m (m + r • (z-m)) < 0 := by
  let v := z-m
  let a := F.Y.dx m * F.rotation m v
  let b := F.Y.dx m * F.T v
  have hv : 0 < a := good_rotation hm (sub_ne_zero.mpr hz)
  have hh : a + b ≤ 0 := by
    have h := angular_ray hm.1 v 1
    simp only [one_smul, one_pow, one_mul, v, add_sub_cancel] at h
    rw [h] at ha
    exact ha
  have hb : b < 0 := by linarith
  have hc : a + r * b < 0 := by
    have h := mul_lt_mul_of_neg_right hr hb
    linarith
  rw [angular_ray hm.1]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (zero_lt_one.trans hr)) hc

private theorem further_interior {K : Set Plane} {z m : Plane} (h : z ∈ interior K) :
    ∃ r : ℝ, 1 < r ∧ m + r • (z-m) ∈ K := by
  have hc : Continuous (fun r : ℝ => m + r • (z-m)) := by fun_prop
  have he : ∀ᶠ r in 𝓝 (1:ℝ), m + r • (z-m) ∈ K := hc.continuousAt.eventually
    (by simpa using mem_interior_iff_mem_nhds.mp h)
  exact ((show ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

private theorem ray_last {K : Set Plane} (hK : IsCompact K) {m z : Plane} (hz : z ∈ K)
    (hne : z ≠ m) :
    ∃ r : ℝ, 1 ≤ r ∧ m + r • (z-m) ∈ K ∧ ∀ s : ℝ, r < s → m + s • (z-m) ∉ K := by
  let v := z - m
  let f := fun r : ℝ => m + r • v
  let S := f ⁻¹' K
  have h1 : 1 ∈ S := by simpa [S, f, v] using hz
  have hc : IsClosed S := hK.isClosed.preimage (by unfold f; fun_prop)
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb : BddAbove S := by
    refine ⟨(C + ‖m‖)/‖v‖, fun t ht => (le_div_iff₀ hv).mpr ?_⟩
    calc
      _ ≤ |t| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hv.le
      _ = ‖f t - m‖ := by simp [f, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖f t‖ + ‖m‖ := norm_sub_le _ _
      _ ≤ C + ‖m‖ := add_le_add_left (hC _ ht) _
  exact ⟨sSup S, le_csSup hb h1, hc.csSup_mem ⟨1,h1⟩ hb, fun s hs h => hs.not_ge (le_csSup hb h)⟩

theorem Frame.angular_nonneg (B : Frame) (h : F.T B.v = 0) (L : Loop F) {m z : Plane}
    (hm : Surrounds (range L.z) m) (he : F.eval m = 0) (hz : z ∈ B.chords L) :
    0 ≤ F.angular m z := by
  by_contra! hn
  have hne : z ≠ m := by rintro rfl; simp [Field.angular, wedge] at hn
  obtain ⟨r,hr,hq,hlast⟩ := ray_last (B.chords_compact L) hz hne
  let q := m + r • (z-m)
  have ha : F.angular m q < 0 := by
    rcases hr.eq_or_lt with h' | h'
    · simpa [q, ← h'] using hn
    · exact angular_further (enclosed_good hm he) hne hn.le h'
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, 1 < s ∧ m + s • (q-m) ∈ B.chords L := by
    by_cases ht : q ∈ range L.z
    · obtain ⟨t,ht⟩ := ht
      rw [← ht] at ha ⊢
      exact B.extend_reversed h L hm he ha
    exact further_interior (B.chords_interior h L hq ht)
  apply hlast (s*r) (by simpa using mul_lt_mul_of_pos_right hs (zero_lt_one.trans_le hr))
  simpa only [q, add_sub_cancel_left, smul_smul] using hs'

/-- At a zero of angular velocity on a regular orbit, the velocity
is a nonzero radial vector. -/
private theorem parallel_velocity {m z : Plane} (hm : m ∈ F.good) (hz : z ≠ m)
    (hn : F.eval z ≠ 0) (he : F.angular m z = 0) :
    ∃ a : ℝ, a ≠ 0 ∧ F.eval z = a • (z-m) := by
  have h := good_rotation hm (sub_ne_zero.mpr hz)
  have hw := (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul h.ne')
  obtain ⟨B,hB⟩ := Frame.exists_frame (z-m) (sub_ne_zero.mpr hz)
  have hy : B.y (F.eval z) = 0 := by rw [Frame.y, hB]; exact hw
  have he' : F.eval z = B.x (F.eval z) • (z-m) := by
    calc
      _ = B.point (B.x (F.eval z)) 0 := by rw [← hy, B.point_xy]
      _ = _ := by rw [← hB]; ext <;> simp [Frame.point]
  exact ⟨_, fun h => hn (by rw [he', h, zero_smul]), he'⟩

private theorem angular_simple {m z : Plane} (hm : m ∈ F.good) (hz : z ≠ m)
    (hn : F.eval z ≠ 0) (he : F.angular m z = 0) :
    fderiv ℝ (F.angular m) z (F.eval z) ≠ 0 := by
  obtain ⟨a,ha,hv⟩ := parallel_velocity hm hz hn he
  let v := z - m
  let f := fun r : ℝ => m + r • v
  let u := F.Y.dx m * F.rotation m v
  let w := F.Y.dx m * F.T v
  have hpos : 0 < u := good_rotation hm (sub_ne_zero.mpr hz)
  have hf : f 1 = z := by simp [f, v]
  have hg : F.angular m ∘ f = fun r => r^2*(u+r*w) := funext fun r => angular_ray hm.1 v r
  have hw : u + w = 0 := by
    have h := congrFun hg 1
    simpa [hf, he] using h.symm
  have hd : HasDerivAt f v 1 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (1:ℝ)).smul_const v).const_add m
  have hc : Differentiable ℝ (F.angular m) := by
    unfold Field.angular wedge Field.eval Poly.eval
    fun_prop
  have hh := (hc (f 1)).hasFDerivAt.comp_hasDerivAt 1 hd
  rw [hg, hf] at hh
  have hk := ((hasDerivAt_id (1:ℝ)).pow 2).mul (((hasDerivAt_id (1:ℝ)).mul_const w).const_add u)
  have heq : fderiv ℝ (F.angular m) z v = w := by simpa [hw] using hh.unique hk
  rw [hv, map_smul, smul_eq_mul, heq]
  exact mul_ne_zero ha (by linarith)

/-- Signed rotation is strictly positive on the whole punctured disk. -/
theorem Frame.chords_angular (B : Frame) (h : F.T B.v = 0) (L : Loop F) {m z : Plane}
    (hm : Surrounds (range L.z) m) (he : F.eval m = 0) (hz : z ∈ B.chords L) (hn : z ≠ m) :
    0 < F.angular m z := by
  have hg := enclosed_good hm he
  refine (B.angular_nonneg h L hm he hz).lt_of_ne' ?_
  intro hzero
  by_cases hp : z ∈ range L.z
  · obtain ⟨t,rfl⟩ := hp
    have hc : Differentiable ℝ (F.angular m) := by
      unfold Field.angular wedge Field.eval Poly.eval
      fun_prop
    have hh := (hc (L.z t)).hasFDerivAt.comp_hasDerivAt t (L.ode t)
    have hmin : IsLocalMin (F.angular m ∘ L.z) t := Eventually.of_forall fun s => by
      change F.angular m (L.z t) ≤ _
      rw [hzero]
      exact B.angular_nonneg h L hm he ⟨s,s,rfl,rfl,le_rfl,le_rfl⟩
    exact angular_simple hg hn (L.regular t) hzero (hmin.hasDerivAt_eq_zero hh)
  obtain ⟨r,hr,hq⟩ := further_interior (m := m) (B.chords_interior h L hz hp)
  exact (angular_further hg hn hzero.le hr).not_ge (B.angular_nonneg h L hm he hq)

end
end FourCycles
