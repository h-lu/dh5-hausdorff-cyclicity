module

public import Solution.LaneFlight

/-! ### Exponential decay and the signed inhomogeneous contribution to height -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def free (r w : ℝ → ℝ) (t : ℝ) := ρ (r 0)*w 0*Real.exp (-t)

def source (r : ℝ → ℝ) (t : ℝ) :=
  (∫ s in (0:ℝ)..t, Real.exp s*v (r s))*Real.exp (-t)

namespace Flight
open intervalIntegral
variable {q : Data} {u T t : ℝ} {r w : ℝ → ℝ} (e : Flight q u T r w)
include e

theorem v_d' (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => Real.exp s*v (r s))
      ((1+V q (r t) (w t))*(Real.exp t*v (r t))) t := by
  convert! (Real.hasDerivAt_exp t).mul ((v_d _).comp t (e.dr ht)) using 1
  dsimp; ring

theorem cont (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun s => Real.exp s*v (r s)) (uIcc 0 t) := by
  rw [uIcc_of_le ht.1]
  exact fun _ hs => (e.v_d' ⟨hs.1,hs.2.trans ht.2⟩).continuousAt.continuousWithinAt

theorem height_eq (ht : t ∈ Icc 0 T) :
    ρ (r t)*w t = free r w t+q.h*source r t := by
  have hh (s) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun z => Real.exp z*(ρ (r z)*w z))
      (q.h*(Real.exp s*v (r s))) s := by
    rw [uIcc_of_le ht.1] at hs
    convert! (Real.hasDerivAt_exp s).mul (e.h_d (t := s) ⟨hs.1,hs.2.trans ht.2⟩) using 1
    ring
  have hm := integral_eq_sub_of_hasDerivAt hh ((e.cont ht).intervalIntegrable.const_mul _)
  rw [integral_const_mul,Real.exp_zero,one_mul] at hm
  rw [free,source,← mul_assoc,hm,Real.exp_neg]
  field_simp; ring

theorem feed (ht : t ∈ Icc 0 T) :
    0 ≤ source r t ∧ source r t ≤ 2*v (r t) ∧
    (t = T → 1 ≤ t → v (r t)/4 ≤ source r t) := by
  let U := fun s => Real.exp s*v (r s)
  let L := fun z => U (max 0 (min z t))
  have heq (s) (hs : s ∈ Icc 0 t) : L s = U s := by
    dsimp [L]; rw [min_eq_left hs.2,max_eq_right hs.1]
  have hc : Continuous L := (e.cont ht).comp_continuous
    (show Continuous (fun z : ℝ => max 0 (min z t)) by fun_prop)
    (fun z => by rw [uIcc_of_le ht.1]; exact ⟨le_max_left _ _,max_le ht.1 (min_le_right _ _)⟩)
  let f := fun s => ∫ z in (0:ℝ)..s, L z
  have hd (s) (hs : s ∈ Icc 0 t) : HasDerivAt f (U s) s := by
    rw [← heq s hs]
    exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hu (s) (hs : s ∈ Icc 0 t) := e.v_d' (t := s) ⟨hs.1,hs.2.trans ht.2⟩
  have hv (s) (hs : s ∈ Icc 0 t) : |V q (r s) (w s)| ≤ 1/2 :=
    (e.strip s ⟨hs.1,hs.2.trans ht.2⟩).radial.1.trans (by norm_num [tiny])
  have hp (s) : 0 < U s := mul_pos (Real.exp_pos _) (vp _)
  have h₁ := Sky.rise ht.1 (fun s hs => ((hu s hs).const_mul 2).sub (hd s hs))
    (m := 0) (fun s hs => by
      change 0 ≤ 2*((1+V q (r s) (w s))*U s)-U s
      linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (hv s hs)).1 (hp s).le])
  have h₂ := Sky.rise ht.1 (fun s hs => ((hd s hs).const_mul 2).sub (hu s hs))
    (m := 0) (fun s hs => by
      change 0 ≤ 2*U s-(1+V q (r s) (w s))*U s
      linarith only [hp s,mul_le_mul_of_nonneg_right (abs_le.mp (hv s hs)).2 (hp s).le])
  have h₃ := Sky.rise ht.1 (fun s hs => hu s hs) (m := 0) (fun s hs =>
    mul_nonneg (by linarith only [(abs_le.mp (hv s hs)).1]) (hp s).le)
  have he : f 0 = 0 := by simp [f]
  change _ ≤ 2*U t-f t-(2*U 0-f 0) at h₁
  change _ ≤ 2*f t-U t-(2*f 0-U 0) at h₂
  change _ ≤ U t-U 0 at h₃
  have h₄ : f t ≥ 0 := by linarith only [h₂,h₃,he]
  have he' : source r t = f t*Real.exp (-t) := by
    unfold source f
    congr 1
    apply integral_congr
    rw [uIcc_of_le ht.1]
    exact fun z hz => (heq z hz).symm
  rw [he']
  change 0 ≤ f t*Real.exp (-t) ∧ f t*Real.exp (-t) ≤ _ ∧ (t = T → 1 ≤ t → _ ≤ f t*Real.exp (-t))
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),le_div_iff₀ (Real.exp_pos _)]
  refine ⟨by simpa using h₄,?_,?_⟩
  · change f t ≤ _
    linarith only [show f t ≤ 2*(Real.exp t*v (r t)) from
      (show f t ≤ 2*U t by linarith only [h₁,hp 0,he])]
  intro heq ht'
  have hm : 2*U 0 ≤ U t := by
    have h₅ : 0 ≤ r 0-r t := by
      rw [heq]; exact sub_nonneg.mpr (e.end_min _ (left_mem_Icc.mpr e.duration.le))
    have hx := Real.add_one_le_exp (t-r t+r 0)
    have hi : 2 ≤ Real.exp (t-r t+r 0) := by linarith only [hx,h₅,ht']
    unfold U v
    rw [Real.exp_zero,one_mul,← Real.exp_add]
    rw [← le_div_iff₀ (Real.exp_pos (-r 0)),← Real.exp_sub]
    convert hi using 2; ring
  have hz : U t/4 ≤ f t := by linarith only [h₂,hm,he]
  rw [le_div_iff₀ (Real.exp_pos _)]
  unfold U at hz
  linarith only [hz]

end Flight

end DH5.Line.Lane
end
