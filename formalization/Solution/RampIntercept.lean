module

public import Solution.RampOrder

/-! ### The limiting intercept on the final part of a saddle passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def intercept (w s : ℝ) := (w+s-1)*Real.exp s

theorem intercept_d {w s : ℝ → ℝ} {t x y : ℝ} (hw : HasDerivAt w x t)
    (hs : HasDerivAt s y t) :
    HasDerivAt (fun r => intercept (w r) (s r)) ((x+(w t+s t)*y)*Real.exp (s t)) t := by
  convert! (((hw.add hs).sub_const 1).mul hs.exp) using 1
  dsimp; ring

theorem intercept_size {w s r : ℝ} (hs : |s| ≤ 2) (hr : |r| ≤ 2) :
    |intercept w s-intercept 0 r| ≤ (|w|+2*|s-r|)*Real.exp 2 := by
  have he : |intercept w s-intercept 0 s| ≤ |w| * Real.exp 2 := by
    rw [intercept,intercept,← sub_mul,show (w+s-1)-(0+s-1) = w by ring,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hs).2) (abs_nonneg _)
  have hh : |intercept 0 s-intercept 0 r| ≤ 2*Real.exp 2*|s-r| := by
    apply slope_bound
    intro t ht
    have ht' : |t| ≤ 2 := abs_le.mpr (uIcc_subset_Icc (abs_le.mp hr) (abs_le.mp hs) ht)
    refine ⟨_,?_,intercept_d (hasDerivAt_const t (0:ℝ)) (hasDerivAt_id' t)⟩
    simp only [zero_add,mul_one,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ht' (Real.exp_le_exp.mpr (abs_le.mp ht').2) (Real.exp_pos _).le (by norm_num)
  exact (abs_sub_le _ (intercept 0 s) _).trans (by linarith only [he,hh])

namespace Law.RampBox
variable {L : Law} {J : Cuts} {j δ M z y t : ℝ} {q : Param} {u : ℝ → ℝ}
    (h : L.RampBox J j δ M)
include h

theorem slope_size (hu : L.RampPath j q z J.Z u) (ht : t ∈ Icc z J.Z) : |u t| ≤ 2 := by
  have ha := atRoot_mem j
  have hb := hu.inside _ ht
  rw [abs_le] at hb ⊢
  unfold a at ha
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,h.basic.short]

theorem end_d (hq : L.Ready j δ M q) (hu : L.RampPath j q z J.Z u) (ht : t ∈ Icc z J.Z) :
    ∃ d, HasDerivAt (fun s => intercept (signed j s) (u s)) d t ∧
      |d| ≤ 3*Real.exp 2*M*q.2.1 := by
  have hb := Real.exp_le_exp.mpr ht.2
  have hh := h.toRampArea.value h.sign hq.near (hb.trans h.chart)
    ((hu.inside _ ht).trans h.room)
  have hd : HasDerivAt (signed j) (signed j t) t := by
    simpa only [mul_one] using! ((hasDerivAt_id' t).exp.const_mul j)
  refine ⟨_,intercept_d hd (hu.ode ht),?_⟩
  rw [h.toRampArea.formula h.sign hq.near (hb.trans h.chart) ((hu.inside _ ht).trans h.room)]
  have hs : 0 < signed j t + u t := hh.sum
  let W := L.remainder (q,signed j t) (u t)
  have he : signed j t + (signed j t+u t)*(q.2.1*W+signed j t*basePart (q,signed j t) (u t)) =
      (signed j t+u t)*(q.2.1*W) := by
    dsimp only [basePart]; field_simp; ring
  rw [he,abs_mul,abs_mul,abs_mul,abs_of_pos hq.pos,abs_of_pos (Real.exp_pos _)]
  have ht' := h.slope_size hu ht
  have hk : |signed j t + u t| ≤ 3 := (abs_add_le _ _).trans (by
    rw [abs_signed h.sign]; linarith only [hb.trans h.end_small,ht'])
  have hc := mul_le_mul_of_nonneg_left (show |W| ≤ M from hh.rest) hq.pos.le
  have hl := mul_le_mul hk hc (by have := hq.pos; positivity) (by norm_num)
  have hp := h.toRampArea.pos
  have hq' := hq.pos
  have he' := mul_le_mul hl (Real.exp_le_exp.mpr (abs_le.mp ht').2) (Real.exp_pos _).le
    (by positivity)
  linarith only [he']

theorem end_estimate (hq : L.Ready j δ M q) (hu : L.RampPath j q z J.Z u)
    (ht : t ∈ Icc z J.Z) (hr : |root j q.1| ≤ 2) :
    |intercept (signed j J.Z) (L.land J q j z)-intercept 0 (root j q.1)| ≤
    (J.Z-t)*(3*Real.exp 2*M*q.2.1)+(Real.exp t+2*|u t-root j q.1|)*Real.exp 2 := by
  have he := Line.Core.oscillation ht.2 (fun _ hs =>
    h.end_d hq hu (Icc_subset_Icc_left ht.1 hs))
  have hh := intercept_size (w := signed j t) (h.slope_size hu ht) hr
  rw [abs_signed h.sign] at hh
  rw [land,hu.path.exit]
  exact (abs_sub_le _ (intercept (signed j t) (u t)) _).trans (add_le_add he hh)

end Law.RampBox

end DH5.Three
end
