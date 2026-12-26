module

public import Solution.Support

/-!
### From unique supports to the disk

The maximizer of x + t y depends continuously on t. As t varies it
attains each intermediate height. This gives the right supporting point
on each horizontal chord, and applying the same construction to the
opposite frame gives the left point. In a radial frame the two monotone
arcs account for all intersections at a fixed height.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace FourCycles
variable {F : Field}

namespace Frame
variable (B : Frame) (L : Loop F)

def opposite : Frame := ⟨-B.v, -B.w, by simpa [wedge] using B.det⟩

@[simp] theorem opposite_y (z : Plane) : B.opposite.y z = -B.y z := by
  dsimp [opposite, y, wedge]; ring

@[simp] theorem opposite_x (z : Plane) : B.opposite.x z = -B.x z := by
  dsimp [opposite, x, wedge]; ring

def tilt (t : ℝ) : Frame :=
  ⟨t • B.v - B.w, B.v, by
    rw [← B.det]; dsimp [wedge]; ring⟩

@[simp] theorem tilt_y (t : ℝ) (z : Plane) :
    (B.tilt t).y z = B.x z + t * B.y z := by
  dsimp [tilt, x, y, wedge]; ring

theorem moving_support :
    ∃ z : ℝ → Plane, Continuous z ∧
      ∀ t, z t ∈ range L.z ∧ ∀ s, (B.tilt t).y (L.z s) ≤ (B.tilt t).y (z t) := by
  choose u hu using fun t : ℝ => Loop_max L (B.tilt t).y (B.tilt t).y_cont
  let z : ℝ → range L.z := fun t => ⟨L.z (u t), mem_range_self _⟩
  let : CompactSpace (range L.z) := isCompact_iff_compactSpace.mp L.compact
  have hc : Continuous z := by
    apply continuous_of_isClosed_graph
    have he : Function.graph z = ⋂ s : ℝ, {p : ℝ × range L.z |
        (B.tilt p.1).y (L.z s) ≤ (B.tilt p.1).y p.2} := by
      ext ⟨t, ⟨x, hx⟩⟩
      obtain ⟨r, rfl⟩ := hx
      rw [Function.mem_graph, mem_iInter]
      constructor
      · intro hz s
        change (B.tilt t).y (L.z s) ≤ (B.tilt t).y (L.z r)
        rw [← show L.z (u t) = L.z r from congrArg Subtype.val hz]
        exact hu t s
      · intro h
        exact Subtype.ext ((B.tilt t).max_unique L (hu t) (t := r) h)
    rw [he]
    apply isClosed_iInter
    intro s
    simp only [tilt_y]
    have hx := B.x_cont.comp (continuous_subtype_val.comp
      (continuous_snd : Continuous (Prod.snd : ℝ × range L.z → range L.z)))
    have hy := B.y_cont.comp (continuous_subtype_val.comp
      (continuous_snd : Continuous (Prod.snd : ℝ × range L.z → range L.z)))
    exact isClosed_le (continuous_const.add (continuous_fst.mul continuous_const))
      (hx.add (continuous_fst.mul hy))
  exact ⟨fun t => z t, continuous_subtype_val.comp hc, fun t => ⟨(z t).2,hu t⟩⟩

theorem support_at_height {c : ℝ}
    (hlo : ∃ s, B.y (L.z s) < c) (hhi : ∃ s, c < B.y (L.z s)) :
    ∃ r t : ℝ, B.y (L.z r) = c ∧
      ∀ s, (B.tilt t).y (L.z s) ≤ (B.tilt t).y (L.z r) := by
  obtain ⟨z,hz,h⟩ := B.moving_support L
  obtain ⟨u,hu⟩ := Loop_max L B.x B.x_cont
  have est (t s : ℝ) : B.x (L.z s) + t * B.y (L.z s) ≤ B.x (L.z u) + t * B.y (z t) := by
    have h₁ := (h t).2 s
    simp only [tilt_y] at h₁
    obtain ⟨r,hr⟩ := (h t).1
    exact h₁.trans (add_le_add_left (hr ▸ hu r) _)
  obtain ⟨a,ha⟩ := hlo
  obtain ⟨b,hb⟩ := hhi
  let t := fun s => (B.x (L.z u) - B.x (L.z s) + 1) / (B.y (L.z s) - c)
  have ht (s : ℝ) (hs : B.y (L.z s) ≠ c) : t s * c < t s * B.y (z (t s)) := by
    have e : t s * (B.y (L.z s) - c) = B.x (L.z u) - B.x (L.z s) + 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hs)
    linarith only [est (t s) s, e]
  have hta : t a < 0 := div_neg_of_pos_of_neg (by linarith [hu a]) (sub_neg.mpr ha)
  have htb : 0 < t b := div_pos (by linarith [hu b]) (sub_pos.mpr hb)
  have hya : B.y (z (t a)) < c := by
    by_contra! hle
    exact (ht a ha.ne).not_ge (mul_le_mul_of_nonpos_left hle hta.le)
  have hyb : c < B.y (z (t b)) := lt_of_mul_lt_mul_left (ht b hb.ne') htb.le
  obtain ⟨d,hd⟩ := intermediate_value_univ (t a) (t b) (B.y_cont.comp hz) ⟨hya.le,hyb.le⟩
  obtain ⟨r,hr⟩ := (h d).1
  exact ⟨r,d,by rw [hr]; exact hd,by rw [hr]; exact (h d).2⟩

/-- A point strictly below every supporting height lies between two hits. -/
theorem strict_chord {p : Plane}
    (hp : ∀ A : Frame, ∃ s, A.y p < A.y (L.z s)) :
    ∃ a b, B.y (L.z a) = B.y p ∧ B.y (L.z b) = B.y p ∧
      B.x (L.z a) < B.x p ∧ B.x p < B.x (L.z b) := by
  have right (A : Frame) : ∃ b, A.y (L.z b) = A.y p ∧ A.x p < A.x (L.z b) := by
    obtain ⟨r,t,hr,h⟩ := A.support_at_height L (by simpa using hp A.opposite) (hp A)
    obtain ⟨s,hs⟩ := hp (A.tilt t)
    have hh := hs.trans_le (h s)
    simp only [tilt_y,hr,add_lt_add_iff_right] at hh
    exact ⟨r,hr,hh⟩
  obtain ⟨a,ha,ha'⟩ := right B.opposite
  obtain ⟨b,hb,hb'⟩ := right B
  exact ⟨a,b,by simpa using ha,hb,by simpa using ha',hb'⟩

theorem Span.two_hits {B : Frame} {L : Loop F} (s : B.Span L) {i j k : ℝ}
    (hij : B.y (L.z i) = B.y (L.z j)) (hkj : B.y (L.z k) = B.y (L.z j)) :
    L.z i = L.z j ∨ L.z i = L.z k ∨ L.z j = L.z k := by
  have rep (r : ℝ) : ∃ u, (u ∈ Icc s.a s.b ∨ u ∈ Icc s.b s.c) ∧ L.z u = L.z r := by
    obtain ⟨u,hu,he⟩ := s.represent r
    exact ⟨u,(le_total u s.b).imp (fun h => ⟨hu.1.le,h⟩) (fun h => ⟨h,hu.2⟩),he⟩
  obtain ⟨u,hu,eu⟩ := rep i
  obtain ⟨v,hv,ev⟩ := rep j
  obtain ⟨w,hw,ew⟩ := rep k
  rw [← eu,← ev] at hij
  rw [← ew,← ev] at hkj
  rw [← eu,← ev,← ew]
  have hik := hij.trans hkj.symm
  rcases hu with hu|hu <;> rcases hv with hv|hv <;> rcases hw with hw|hw
  all_goals first
    | exact Or.inl (congrArg L.z (s.mono.injOn hu hv hij))
    | exact Or.inl (congrArg L.z (s.anti.injOn hu hv hij))
    | exact Or.inr (Or.inl (congrArg L.z (s.mono.injOn hu hw hik)))
    | exact Or.inr (Or.inl (congrArg L.z (s.anti.injOn hu hw hik)))
    | exact Or.inr (Or.inr (congrArg L.z (s.mono.injOn hv hw hkj.symm)))
    | exact Or.inr (Or.inr (congrArg L.z (s.anti.injOn hv hw hkj.symm)))
end Frame
end FourCycles
end
