module

public import Solution.RoofZone

/-! ### Crossing the whole upper chart with a polynomial tilt estimate -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {e c d δ M z : ℝ}

theorem drift {u : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (h₀ : u (-1) = 0)
    (hd : ∀ t ∈ Icc (-1:ℝ) 1, ∃ d, HasDerivAt u d t ∧ |d| ≤ |u t|+r) :
    |u 1| ≤ r*Real.exp 2 := by
  have aux (w : ℝ → ℝ) (hw : w (-1) = 0)
      (hh : ∀ t ∈ Icc (-1:ℝ) 1, ∃ d, HasDerivAt w d t ∧ |d| ≤ |w t|+r) :
      w 1 ≤ r*Real.exp 2 := by
    let v := fun t => r*(Real.exp (t+1)-1)
    have he : w 1-v 1 ≤ 0 := by
      apply no_escape (g := id) (u := w-v) (a := -1) (b := 1) (by norm_num)
        (by simp [v,hw])
      intro t ht
      obtain ⟨d,hw',hh'⟩ := hh _ ht
      have hv : HasDerivAt v (r*Real.exp (t+1)) t := by
        simpa only [mul_one] using! (((hasDerivAt_id' t).add_const 1).exp.sub_const 1).const_mul r
      refine ⟨_,_,hw'.sub hv,hasDerivAt_id t,fun hi => ?_⟩
      have hp : 0 ≤ v t := mul_nonneg hr (sub_nonneg.mpr
        (Real.one_le_exp_iff.mpr (by linarith only [ht.1])))
      have hw' : 0 < w t := hp.trans_lt (sub_pos.mp hi)
      rw [abs_of_pos hw'] at hh'
      simp only [Pi.sub_apply,v]
      linarith only [le_abs_self d,hh']
    norm_num [v] at he
    linarith only [he,hr]
  exact abs_le.mpr ⟨neg_le.mp (aux (-u) (by simp [h₀]) (fun t ht => by
    obtain ⟨d,h,he⟩ := hd _ ht
    exact ⟨_,h.neg,by simpa using he⟩)),aux _ h₀ hd⟩

structure RoofPath (L : Law) (q : Param) (z M : ℝ) (u : ℝ → ℝ) : Prop where
  path : L.roof.Path 1 (q,-1,z) u
  range : ∀ t ∈ Icc (-1:ℝ) 1, |u t-z| ≤ 4*M/q.2.1 ∧ u t ≤ -1/q.2.1

namespace RoofZone
variable (h : L.RoofZone δ M e)
include h

theorem path (hc : Close δ (c,e,d)) (hz : z ≤ -(1+4*M)/e) :
    ∃ u, L.RoofPath (c,e,d) z M u := by
  have he := h.pos_e
  have hM : 0 < M := one_pos.trans h.large
  have aux (y : ℝ) (hh : |y-z| ≤ (1- -1)*(2*M/e)) :
      |y-z| ≤ 4*M/e ∧ y ≤ -1/e := by
    rw [show (1- -1)*(2*M/e) = 4*M/e by ring] at hh
    rw [show -(1+4*M)/e = -1/e-4*M/e by ring] at hz
    exact ⟨hh,by linarith only [hz,(abs_le.mp hh).2]⟩
  obtain ⟨u,hu,hh⟩ := System.bounded (F := L.roof) (p := (c,e,d)) (z := z)
    (by norm_num : (-1:ℝ) ≤ 1) (by positivity : 0 < 2*M/e) (fun t ht y hy =>
      h.estimate hc (aux y hy).2 ht)
  exact ⟨u,hu,fun _ ht => aux _ (hh _ ht)⟩

theorem cross (hc : Close δ (c,e,d)) (hz : z ≤ -(1+4*M)/e) :
    L.roof.Good 1 ((c,e,d),-1,z) ∧ |L.across (c,e,d) z-z| ≤ 4*M/e ∧
      |L.across (c,e,d) z-L.across (c,e,0) z| ≤ M*|d| / e*Real.exp 2 := by
  obtain ⟨u,hu⟩ := h.path hc hz
  obtain ⟨v,hv⟩ := h.path hc.flat hz
  refine ⟨hu.path.good,?_⟩
  rw [across,across,hu.path.exit,hv.path.exit]
  refine ⟨(hu.range 1 (right_mem_Icc.mpr (by norm_num))).1,?_⟩
  have he := h.pos_e
  have hM : 0 < M := one_pos.trans h.large
  apply drift (u := u-v) (by positivity)
  · exact sub_eq_zero.mpr (hu.path.1.trans hv.path.1.symm)
  intro t ht
  have hh := h.difference hc hc.flat (hu.range _ ht).2 (hv.range _ ht).2 ht
  rw [sub_zero] at hh
  have ht' : t ∈ uIcc (-1:ℝ) 1 := by rwa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact ⟨_,(hu.path.at_time ht').2.sub (hv.path.at_time ht').2,hh⟩

end RoofZone

end DH5.Three.Law
end
