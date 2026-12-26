module

public import Solution.ProfileShape

/-! ### Last contact with a supporting line and the regular continuation -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

theorem envelope_at {f v : ℝ → ℝ} {x : ℝ}
    (hv : ContinuousAt v x) (h : ∀ᶠ s in 𝓝 x, ∀ t, f s + v s*(t-s) ≤ f t) :
    HasDerivAt f (v x) x := by
  have h₀ := h.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine hv.continuousWithinAt.tendsto.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht h'
      rw [slope_def_field,le_div_iff_of_neg (sub_neg.mpr ht)]
      linarith only [h' x]
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,div_le_iff_of_neg (sub_neg.mpr ht)]
    linarith only [h₀ t]
  refine tendsto_const_nhds.squeeze' hv.continuousWithinAt.tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr ht)]
    linarith only [h₀ t]
  filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht h'
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr ht)]
  linarith only [h' x]

theorem last_contact {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : Continuous f)
    (hm : Monotone f) (hp : ∀ t, 0 ≤ f t) (ha : f a = 0)
    (hb : ∀ t, b < t → 0 < f t) :
    ∃ r ∈ Icc a b, (∀ t, t ≤ r → f t = 0) ∧ (∀ t, r < t → 0 < f t) := by
  have hk : IsCompact (Icc a b ∩ f ⁻¹' {0}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨r,⟨hr,he⟩,hu⟩ := hk.exists_isGreatest ⟨a,⟨le_rfl,hab⟩,ha⟩
  change f r = 0 at he
  refine ⟨r,hr,fun t ht => le_antisymm ((hm ht).trans_eq he) (hp t),fun t ht => ?_⟩
  rcases lt_or_ge b t with h|h
  · exact hb t h
  exact (hp t).lt_of_ne (fun h' => ht.not_ge (hu ⟨⟨hr.1.trans ht.le,h⟩,h'.symm⟩))

theorem decay {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Continuous f)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (-f t) t) : f b = f a*Real.exp (a-b) := by
  let g (t) := f t * Real.exp t
  have hg (t) (ht : t ∈ Ioo a b) : HasDerivAt g 0 t := by
    convert! (hd t ht).mul (Real.hasDerivAt_exp t) using 1
    ring
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hab
    (hc.mul Real.continuous_exp).continuousOn hg
  have h := sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hab).ne')
  rw [Real.exp_sub,← mul_div_assoc,eq_div_iff (Real.exp_pos b).ne']
  exact h

namespace Chart
def leftShape (r s : ℝ) := if s ≤ r then 0 else s-1+(1-r)*Real.exp (r-s)
def rightShape (r s : ℝ) := if s ≤ r then -s else -r*Real.exp (r-s)

namespace Profile
variable {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → Params} {C : ι → Orbit}
    {u v : ℝ → ℝ} {t : ℝ}

theorem left_zero (h : Profile l p C 0 u v) (ht : t ≤ 0) : v t = 0 := by
  by_contra he
  have hp := (h.nonneg t).2.lt_of_ne (Ne.symm he)
  linarith only [hp,ht,(h.zero_left_tangent hp).1.1]

theorem left_shape (h : Profile l p C 0 u v) (hl : ∀ s, s-1 ≤ v s) :
    ∃ r ∈ Icc (0:ℝ) 1, v = leftShape r := by
  obtain ⟨r,hr,h₀,hp⟩ := last_contact zero_le_one h.continuous.2 h.mono
    (fun s => (h.nonneg s).2) (h.left_zero le_rfl) (fun s hs => (sub_pos.mpr hs).trans_le (hl s))
  refine ⟨r,hr,?_⟩
  funext t
  rw [leftShape]
  split
  · exact h₀ _ ‹_›
  rename_i ht
  have hv := h.continuous.2
  have hd (s) (hs : s ∈ Ioo r t) : HasDerivAt v (s-v s) s := by
    apply envelope_at (v := fun a => a-v a) (continuous_id.sub hv).continuousAt
    filter_upwards [Ioi_mem_nhds hs.1] with u hu
    exact (h.zero_left_tangent (hp u hu)).2
  have he := decay (f := fun s => v s-s+1) (lt_of_not_ge ht)
    ((hv.sub continuous_id).add continuous_const) (by
      intro s hs
      convert! ((hd s hs).sub (hasDerivAt_id' s)).add_const 1 using 1
      ring)
  rw [h₀ r le_rfl] at he
  linarith only [he]

theorem right_shape (h : Profile l p C 1 u v) :
    ∃ r ∈ Icc (-1:ℝ) 0, u = rightShape r := by
  let g := fun s => u s + s
  have hg : Continuous g := h.continuous.1.add continuous_id
  have hm : Monotone g := by
    intro s t hst
    have h' := (abs_le.mp (h.lipschitz s t).1).2
    rw [abs_of_nonpos (sub_nonpos.mpr hst)] at h'
    unfold g
    linarith only [h']
  have hn (s) : 0 ≤ g s := by simpa [g] using (h.angular s).1
  have ha : g (-1) = 0 := by
    apply le_antisymm _ (hn _)
    by_contra! hp
    have hv := (h.one_right_tangent (t := -1) hp).1.1
    unfold g at hp
    linarith only [hv,hp]
  obtain ⟨r,hr,h₀,hp⟩ := last_contact (by norm_num : (-1:ℝ) ≤ 0) hg hm hn ha
    (fun t ht => add_pos_of_nonneg_of_pos (h.nonneg t).1 ht)
  have he (t) (ht : t ≤ r) : u t = -t := eq_neg_of_add_eq_zero_left (h₀ t ht)
  refine ⟨r,hr,?_⟩
  funext t
  rw [rightShape]
  split
  · exact he t ‹_›
  rename_i ht
  rw [← he r le_rfl]
  apply decay (lt_of_not_ge ht) h.continuous.1
  intro s hs
  apply envelope_at (v := fun a => -u a) h.continuous.1.neg.continuousAt
  filter_upwards [Ioi_mem_nhds hs.1] with x hx
  simpa only [neg_mul,← sub_eq_add_neg] using (h.one_right_tangent (t := x) (hp x hx)).2

end Profile
end Chart
end DH5
end
