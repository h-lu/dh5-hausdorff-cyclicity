module

public import Solution.ShotBounded

/-! ### A common range in log radius for the upper vertical crossing -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {t e c d δ M z y : ℝ} {q : Param}

theorem high_eq (he : 0 < q.2.1) :
    L.high q t z = q.2.1 * L.angular ((q,Real.exp z/q.2.1),t) := by
  dsimp [high,cross,angular]
  rw [mul_div_cancel₀ _ he.ne']
  field_simp

theorem roof_eq (he : 0 < q.2.1) :
    L.roof.rhs q t z = L.scaled ((q,Real.exp z/q.2.1),t) / q.2.1 := by
  change -L.rise q t z / L.high q t z = _
  rw [high_eq he]
  dsimp [scaled,rise]
  rw [mul_div_cancel₀ _ he.ne',← div_mul_eq_div_div,mul_comm q.2.1]

structure RoofZone (L : Law) (δ M e : ℝ) : Prop extends RoofBound L δ M where
  pos_e : 0 < e
  short : Real.exp (-1/e)/e ≤ δ
  slow : M*Real.exp (-1/e)/e^2 ≤ 1

theorem RoofBound.zone (h : L.RoofBound δ M) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), L.RoofZone δ M e := by
  have hh := flat one_pos 1
  simp only [pow_one] at hh
  have ht := (flat one_pos 2).const_mul M
  rw [mul_zero] at ht
  filter_upwards [eventually_mem_nhdsWithin,hh.eventually_lt_const h.rad,
    ht.eventually_lt_const one_pos] with e he hp hu
  exact ⟨h,he,hp.le,by rw [mul_div_assoc]; exact hu.le⟩

namespace RoofZone
variable (h : L.RoofZone δ M e)
include h

theorem dist_bound (hc : Close δ (c,e,d)) (hz : z ≤ -1/e) :
    dist ((c,e,d),Real.exp z/e) (center,0) ≤ δ := by
  have he := h.pos_e
  rw [Prod.dist_eq,max_le_iff,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
  exact ⟨close_dist.mp hc,(div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hz) he.le).trans h.short⟩

theorem estimate (hc : Close δ (c,e,d)) (hz : z ≤ -1/e) (ht : t ∈ Icc (-1:ℝ) 1) :
    ((c,e,d),t,z) ∈ L.roof.domain ∧ |L.roof.rhs (c,e,d) t z| < 2*M/e := by
  have he : 0 < (c,e,d).2.1 := h.pos_e
  have hh := h.dist_bound hc hz
  constructor
  · change 0 < L.high _ _ _
    rw [high_eq he]
    exact mul_pos h.pos_e (h.pos _ hh _ ht)
  rw [roof_eq he,abs_div,abs_of_pos he]
  exact div_lt_div_of_pos_right ((h.size _ hh _ ht).trans_lt (by linarith only [h.large])) h.pos_e

theorem difference {d' : ℝ} (hc : Close δ (c,e,d)) (hc' : Close δ (c,e,d'))
    (hz : z ≤ -1/e) (hy : y ≤ -1/e) (ht : t ∈ Icc (-1:ℝ) 1) :
    |L.roof.rhs (c,e,d) t z - L.roof.rhs (c,e,d') t y| ≤
      |z-y| + M * |d-d'| / e := by
  have he := h.pos_e
  have hM : 0 < M := one_pos.trans h.large
  have hh := h.lip _ _ (h.dist_bound hc hz) (h.dist_bound hc' hy) _ ht
  have h₀ : |Real.exp z-Real.exp y| ≤ Real.exp (-1/e)*|z-y| := by
    apply slope_bound
    intro r hr
    refine ⟨_,?_,Real.hasDerivAt_exp _⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (hr.2.trans (max_le hy hz))
  rw [roof_eq (q := (c,e,d)) he,roof_eq (q := (c,e,d')) he,← sub_div,abs_div,abs_of_pos he]
  refine (div_le_div_of_nonneg_right hh he.le).trans ?_
  rw [Prod.dist_eq,show dist (c,e,d) (c,e,d') = |d-d'| by simp [Prod.dist_eq,Real.dist_eq],
    Real.dist_eq,← sub_div,abs_div,abs_of_pos he]
  rcases le_total |d-d'| (|Real.exp z-Real.exp y|/e) with hl|hl
  · rw [max_eq_right hl]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← mul_div_assoc,← div_mul_eq_div_div]
    have hk := mul_le_mul_of_nonneg_left h₀ hM.le
    have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos he)).mp h.slow) (abs_nonneg (z-y))
    rw [div_le_iff₀ (by positivity)]
    linarith only [hk,hs]
  rw [max_eq_left hl]
  exact le_add_of_nonneg_left (abs_nonneg _)

end RoofZone

end DH5.Three.Law
end
