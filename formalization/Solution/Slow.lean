module

public import Solution.Terminal

/-! ### Tracking a scalar field and the two derivatives of its transit time -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

structure Slow (x f G H B g h : ℝ → ℝ) (T b d : ℝ) : Prop where
  time : 0 < T
  width : 0 < b
  small : b ≤ 1/2097152
  far : 1/2 ≤ |x T-x 0|
  ode : ∀ t ∈ Icc 0 T, HasDerivAt x (f t) t
  diff : ∀ t ∈ Icc 0 T, ∀ y, |y-x t| ≤ decay (16*b) t →
    ContDiffAt ℝ 1 B y ∧ HasDerivAt B (g y) y ∧ HasDerivAt g (h y) y ∧
      |g y| ≤ 1/32 ∧ |h y| ≤ 1/2 ∧ |h y-h (x t)| ≤ |y-x t|
  approx : ∀ t ∈ Icc 0 T, |f t-B (x t)| ≤ fast b t ∧
    |G t-g (x t)| ≤ fast b t ∧ |H t-h (x t)| ≤ fast b t
  endTime : |d| ≤ fast b T

structure Projection (x B g : ℝ → ℝ) (T b : ℝ) (y : ℝ → ℝ) : Prop
    extends Crosses y (B ∘ y) (g ∘ y) T where
  last : y T = x T
  near : ∀ t ∈ Icc 0 T, |y t-x t| ≤ decay (16*b) t

variable {x f G H B g h y u v : ℝ → ℝ} {T b d : ℝ}

theorem spatial {A D : ℝ → ℝ} {z r K w : ℝ}
    (h : ∀ s, |s-z| ≤ r → HasDerivAt A (D s) s ∧ |D s| ≤ K) (hw : |w-z| ≤ r) :
    |A w-A z| ≤ K * |w-z| := by
  have hr := (abs_nonneg _).trans hw
  have hi (s) (hs : s ∈ Icc (z-r) (z+r)) : |s-z| ≤ r :=
    abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  simp only [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := D)
    (fun s hs => (h s (hi s hs)).1.hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact (h s (hi s hs)).2) (convex_Icc _ _)
    ⟨by linarith,by linarith⟩
    ⟨by linarith only [(abs_le.mp hw).1],by linarith only [(abs_le.mp hw).2]⟩

namespace Slow
variable (m : Slow x f G H B g h T b d)
include m

theorem track : Tracking x f B T b := by
  refine ⟨m.time.le,m.width,m.ode,fun t ht y hy => (m.diff t ht y hy).1,?_⟩
  intro t ht y hy
  have he := spatial (fun s hs => ⟨(m.diff t ht s hs).2.1,(m.diff t ht s hs).2.2.2.1⟩) hy
  rw [abs_sub_comm (B y)] at he
  refine (abs_sub_le _ (B (x t)) _).trans ?_
  linarith only [he,(m.approx _ ht).1,fast_decay m.width.le ht.1,abs_nonneg (y-x t)]

theorem project : ∃ y, Projection x B g T b y := by
  obtain ⟨y,he,hy⟩ := m.track.project
  have hg (t) (ht : t ∈ Icc 0 T) := m.diff t ht _ (hy t ht).1
  refine ⟨y,⟨m.time,fun t ht => (hy t ht).2,fun t ht =>
    (hg t ht).2.1.comp t (hy t ht).2,fun t ht =>
    ((hg t ht).2.2.1.continuousAt.comp (x := t) (f := y)
      (hy t ht).2.continuousAt).continuousWithinAt,
    fun t ht => (hg t ht).2.2.2.1,?_⟩,he,fun t ht => (hy t ht).1⟩
  have hn := (hy 0 (left_mem_Icc.mpr m.time.le)).1
  rw [decay_zero] at hn
  rw [he]
  linarith only [hn,m.far,m.small,abs_sub_le (x T) (y 0) (x 0)]

theorem compare (p : Projection x B g T b y)
    (r : Response G H T (f T) (G T-d/f T) u v) :
    Match G H (g ∘ y) (h ∘ y) u v (B ∘ y) (g ∘ y) T (65536*b) 1 := by
  have hu (t) (ht : t ∈ Icc 0 T) := m.diff t ht _ (p.near t ht)
  have hb := m.width
  have hh := m.small
  have hv := model (B := B) (x := y) p.ode (fun _ ht => (hu _ ht).2.1)
    (fun _ ht => (hu _ ht).2.2.1)
  have hT := right_mem_Icc.mpr m.time.le
  have hf := p.floor T hT
  simp only [comp_apply,p.last] at hf
  have hz := terminal hb (by linarith only [hh]) m.time.le hf (m.approx T hT).1
    (m.approx T hT).2.1 m.endTime
  refine ⟨m.time.le,by positivity,by linarith only [hh],zero_le_one,
    ⟨r.speed,r.slope,rfl,rfl⟩,hv,p.ne,fun _ ht =>
      (p.bound _ ht).trans (by norm_num),?_,?_,?_,?_,?_⟩
  · intro t ht
    have hh₁ := (m.diff t ht (x t) (by rw [sub_self,abs_zero]; exact
      (decay_pos (by positivity) _).le)).2.2.2.2.1
    linarith only [hh₁,(m.approx _ ht).2.2,fast_decay hb.le ht.1,decay_le hb.le ht.1,
      abs_sub_abs_le_abs_sub (H t) (h (x t)),hh]
  · intro t ht
    have he := spatial (fun s hs => ⟨(m.diff t ht s hs).2.2.1,(m.diff t ht s hs).2.2.2.2.1⟩)
      (p.near t ht)
    rw [abs_sub_comm (g (y t))] at he
    rw [comp_apply,decay_mul]
    refine (abs_sub_le _ (g (x t)) _).trans ?_
    have hn := p.near t ht
    rw [decay_mul] at hn
    linarith only [hn,he,(m.approx t ht).2.1,fast_decay hb.le ht.1,decay_pos hb t]
  · intro t ht
    have he := (hu t ht).2.2.2.2.2
    rw [abs_sub_comm (h (y t))] at he
    rw [comp_apply,decay_mul]
    refine (abs_sub_le _ (h (x t)) _).trans ?_
    have hn := p.near t ht
    rw [decay_mul] at hn
    linarith only [hn,he,(m.approx t ht).2.2,fast_decay hb.le ht.1,decay_pos hb t]
  · rw [r.last,comp_apply,p.last]; exact hz.1
  rw [r.final,comp_apply,comp_apply,p.last]; exact hz.2

end Slow

end DH5.Track
end
