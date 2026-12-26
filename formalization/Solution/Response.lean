module

public import Solution.Tracking

/-! ### Relative velocity and logarithmic derivative estimates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

variable {u v w z G H g h : ℝ → ℝ} {T b K a c A B : ℝ}

/-- The model velocity w stays nonzero and both errors at the far endpoint
are measured relative to that velocity. -/
structure Match (G H g h u v w z : ℝ → ℝ) (T b K : ℝ) : Prop where
  time : 0 ≤ T
  small : 0 < b
  bound : b ≤ 1/16
  size : 0 ≤ K
  actual : Response G H T (u T) (v T) u v
  model : Response g h T (w T) (z T) w z
  ne : ∀ t ∈ Icc 0 T, w t ≠ 0
  little : ∀ t ∈ Icc 0 T, |g t| ≤ 1/8
  large : ∀ t ∈ Icc 0 T, |H t| ≤ K
  first : ∀ t ∈ Icc 0 T, |G t - g t| ≤ decay b t
  second : ∀ t ∈ Icc 0 T, |H t - h t| ≤ decay b t
  speed : |u T/w T-1| ≤ decay b T
  slope : |(v T-z T)/w T| ≤ decay b T

namespace Match
variable (m : Match G H g h u v w z T b K)
include m

theorem relative (t : ℝ) (ht : t ∈ Icc 0 T) : |u t/w t-1| ≤ 16*decay b t := by
  rw [← decay_mul]
  apply estimate (u := fun s => u s / w s - 1)
    (f := fun s => (G s-g s)*(u s/w s-1+1)) m.time m.small _ _ _ t ht
  · intro s hs
    have hn := m.ne _ hs
    convert! ((m.actual.speed s hs).div (m.model.speed s hs) hn).sub_const 1 using 1
    field_simp; ring
  · intro s hs
    rw [abs_mul]
    have hs₁ := m.first s hs
    have hs₂ : |G s-g s| ≤ 1/8 :=
      (hs₁.trans (decay_le m.small.le hs.1)).trans (m.bound.trans (by norm_num))
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))
    rw [abs_one]
    linarith only [hs₁,mul_le_mul_of_nonneg_right hs₂ (abs_nonneg (u s/w s-1))]
  exact m.speed.trans (decay_mono (by linarith only [m.small]) _)

theorem curvature :
    |(v 0-z 0)/w 0| ≤ 16*((16*K+1)*b) := by
  have hK := m.size
  have hb := m.small
  apply signed (u := fun s => (v s-z s)/w s)
    (f := fun s => H s*(u s/w s-1)+(H s-h s)-g s*((v s-z s)/w s)) m.time (by positivity)
  · intro s hs
    have hn := m.ne _ hs
    convert! ((m.actual.slope s hs).sub (m.model.slope s hs)).div (m.model.speed _ hs) hn using 1
    rw [Pi.sub_apply]; field_simp; ring
  · intro s hs
    rw [decay_mul]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul,abs_mul]
    have hm := mul_le_mul (m.large s hs) (m.relative s hs) (abs_nonneg _) hK
    linarith only [hm,m.second s hs,
      mul_le_mul_of_nonneg_right (m.little s hs) (abs_nonneg ((v s-z s)/w s))]
  exact m.slope.trans (decay_mono (by nlinarith only [mul_nonneg hK hb.le,hb]) _)

theorem speed_bound : |u 0/w 0-1| ≤ 16*b := by
  simpa only [decay_zero] using m.relative 0 (left_mem_Icc.mpr m.time)

end Match

theorem model {B : ℝ → ℝ} {x : ℝ → ℝ} {g h : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt x (B (x t)) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivAt B (g (x t)) (x t))
    (hh : ∀ t ∈ Icc 0 T, HasDerivAt g (h (x t)) (x t)) :
    Response (g ∘ x) (h ∘ x) T (B (x T)) (g (x T)) (B ∘ x) (g ∘ x) :=
  ⟨fun t ht => (hg t ht).comp t (hd t ht),fun t ht => (hh t ht).comp t (hd t ht),rfl,rfl⟩

theorem growth {G : ℝ → ℝ} (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (G t*u t) t)
    (hg : ∀ t ∈ Icc 0 T, |G t| ≤ K) (t s : ℝ) (ht : t ∈ Icc 0 T)
    (hs : s ∈ Icc 0 T) (hc : ContinuousOn G (Icc 0 T)) :
    ∃ r ∈ Icc (-K*|s-t|) (K*|s-t|), u s = Real.exp r * u t := by
  have hh := uIcc_subset_Icc ht hs
  refine ⟨_,?_,linear_eq (hc.mono hh) (fun _ hz => hu _ (hh hz))⟩
  rw [neg_mul,mem_Icc,← abs_le]
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := s) (C := K) (f := G)
      (fun r hr => by rw [Real.norm_eq_abs]; exact hg r (hh (uIoc_subset_uIcc hr)))

end DH5.Track
end
