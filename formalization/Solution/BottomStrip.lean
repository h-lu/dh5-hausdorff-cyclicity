module

public import Solution.BottomDiff

/-! ### A fixed strip containing all lower passages of marked cycles -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom

def a : ℝ := 1/64

theorem a_pos : 0 < a := by norm_num [a]

theorem a_small : a ≤ 1/4 := by norm_num [a]

theorem at_right {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => W (C i) t) atTop (𝓝 (1+t)) := by
  have hu := Infinity.right_limit h (s := fun _ => -t⁻¹) tendsto_const_nhds
  have he : t * max (1 - -t⁻¹) 0 = 1+t := by
    rw [sub_neg_eq_add,max_eq_left (by positivity)]
    field_simp; ring
  rw [← he]
  exact (hu.const_mul t).congr' (Eventually.of_forall fun i => (U_eq (h.orbit i) ht).symm)

theorem at_left {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/32) :
    ∀ᶠ i in atTop, 1-t-a/8 < W (C i) (-t) ∧ W (C i) (-t) < 1-t+a/8 := by
  by_contra he
  let A := fun i => 1-t-a/8 < W (C i) (-t) ∧ W (C i) (-t) < 1-t+a/8
  have hn : (atTop ⊓ 𝓟 {i | ¬ A i} : Filter ℕ).NeBot :=
    frequently_iff_neBot.mp (not_eventually.mp he)
  let l := Ultrafilter.of (atTop ⊓ 𝓟 {i | ¬ A i} : Filter ℕ)
  have hl : ↑l ≤ (atTop : Filter ℕ) := (Ultrafilter.of_le _).trans inf_le_left
  have hm : ∀ᶠ i in l, ¬ A i := (le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right))
  obtain ⟨u,v,hg⟩ := Chart.select_profile h (Or.inl rfl) hl
  obtain ⟨r,hr,hv⟩ := hg.left_shape (fun s => (hg.zero_barrier h hl s).2)
  have hw : Tendsto (fun i => W (C i) (-t)) l (𝓝 (t*v t⁻¹)) := by
    apply ((hg.left _).const_mul _).congr'
    filter_upwards with i
    rw [V_eq (h.orbit i) (neg_neg_of_pos ht),inv_neg,neg_neg,neg_neg]
  have ht₁ : 32 ≤ t⁻¹ := by rw [le_inv_comm₀ (by norm_num) ht]; simpa [one_div] using ht'
  have he' : t*v t⁻¹ = 1-t+t*((1-r)*Real.exp (r-t⁻¹)) := by
    rw [hv,Chart.leftShape,ite_eq_right (by linarith only [hr.2,ht₁])]
    field_simp
  have hb : 0 ≤ t*((1-r)*Real.exp (r-t⁻¹)) ∧ t*((1-r)*Real.exp (r-t⁻¹)) < a/8 := by
    have hexp : Real.exp (r-t⁻¹) ≤ 1/32 := by
      rw [← neg_sub,Real.exp_neg,inv_le_comm₀ (by positivity) (by norm_num)]
      linarith only [Real.add_one_le_exp (t⁻¹-r),hr.2,ht₁]
    have hr' := sub_nonneg.mpr hr.2
    have h' := mul_le_of_le_one_left (Real.exp_pos (r-t⁻¹)).le (by linarith only [hr.1] : 1-r ≤ 1)
    exact ⟨by positivity,(mul_le_mul ht' (h'.trans hexp) (by positivity) (by norm_num)).trans_lt
      (by norm_num [a])⟩
  have ha := a_pos
  have hp := hw.eventually_const_lt (by linarith only [ha,hb.1,he'] : 1-t-a/8 < t*v t⁻¹)
  have hq := hw.eventually_lt_const (by linarith only [hb.2,he'] : t*v t⁻¹ < 1-t+a/8)
  exact (hm.and (hp.and hq)).exists.elim fun _ hi => hi.1 hi.2

structure Strip (p : Params) (C : Orbit) : Prop where
  orbit : marked (normalField p) 0 C
  field : rootLocation p 1
  delta : 0 < p.δ
  eps : 0 < p.ε
  bounds : ∀ t ∈ Icc (-a) a, W C t ∈ Ioo (3/4:ℝ) (5/4) ∧ F p t (W C t) ∈ Ioo (0:ℝ) 2

theorem strip {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    ∀ᶠ i in atTop, Strip (p i) (C i) := by
  have ha := a_pos
  have he := at_left h ha (by norm_num [a])
  have hf := at_left h (show 0 < 2*a by positivity) (by norm_num [a])
  have hg := at_right h ha
  have hh := at_right h (show 0 < 2*a by positivity)
  filter_upwards [he,hf,hg.eventually (Ioo_mem_nhds (by linarith only [ha] : 1+a-a/8 < 1+a)
    (by linarith only [ha] : 1+a < 1+a+a/8)),
    hh.eventually_lt_const (by linarith only [ha] : 1+2*a < 1+2*a+a/8),
    h.roots.1,h.roots.2 1 one_pos] with i hi hj hk hl hn hm
  refine ⟨h.orbit i,hm.2,hn.1,h.norm.1 i,fun t ht => ?_⟩
  have hv := envelope (h.orbit i)
  have hs := hv (-a) (-(2*a))
  have ht' := hv a (2*a)
  dsimp only at hs ht'
  have h₁ : 0 < F (p i) (-a) (W (C i) (-a)) := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hs,hi.1,hj.2,ha]
  have h₂ : F (p i) a (W (C i) a) < 2 := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [ht',hk.1,hl,ha]
  have h₃ := h₁.trans_le (hv.monotone ht.1)
  have h₄ := (hv.monotone ht.2).trans_lt h₂
  refine ⟨⟨?_,?_⟩,h₃,h₄⟩
  · have hu := hv (-a) t
    dsimp only at hu
    have hh' := mul_nonneg h₁.le (sub_nonneg.mpr ht.1)
    have hsmall : 3/4 < 1-a-a/8 := by norm_num [a]
    linarith only [hsmall,hi.1,hu,hh']
  have hu := hv t a
  dsimp only at hu h₃
  have hh' := mul_nonneg h₃.le (sub_nonneg.mpr ht.2)
  have hsmall : 1+a+a/8 < 5/4 := by norm_num [a]
  linarith only [hsmall,hk.2,hu,hh']

end DH5.Bottom
end
