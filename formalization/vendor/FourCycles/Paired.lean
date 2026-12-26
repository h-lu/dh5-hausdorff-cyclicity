module

public import FourCycles.Projection

@[expose] public section

/-!
# Comparing consecutive Liénard excursions (§§2 and 3)

This comparison applies when the damping has a strict sign near the mark.
The energies on two arcs are compared at equal section coordinate. At a
possible first contact, a shift of the section coordinate makes the total
energy increase on both arcs locally. This avoids dividing by the speed at
singular endpoints. Only two successive excursions are needed.
-/

namespace FourCycles.Paired

open Set Filter
open scoped Topology

private theorem common_level {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (he : f a = f b) {P Q : ℝ → Prop}
    (ha : ∀ᶠ t in 𝓝[>] a, P t ∧ f a < f t)
    (hb : ∀ᶠ t in 𝓝[<] b, Q t ∧ f b < f t) :
    ∃ s t, P s ∧ Q t ∧ f s = f t := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ha
  obtain ⟨v, hv, ht⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp hb
  have hu' := (hs ⟨hu, le_rfl⟩).2
  have hv' := (ht ⟨le_rfl, hv⟩).2
  have hm : f a < min (f u) (f v) := lt_min hu' (he.trans_lt hv')
  obtain ⟨s, hs', es⟩ := intermediate_value_Icc hu.le hf.continuousOn ⟨hm.le, min_le_left _ _⟩
  obtain ⟨t, ht', et⟩ := intermediate_value_Icc' hv.le hf.continuousOn
    ⟨he.symm.le.trans hm.le, min_le_right _ _⟩
  have h₁ : a < s := hs'.1.lt_of_ne fun h => hm.ne ((congrArg f h).trans es)
  have h₂ : t < b := ht'.2.lt_of_ne fun h => hm.ne (he.trans ((congrArg f h.symm).trans et))
  exact ⟨s, t, (hs ⟨h₁, hs'.2⟩).1, (ht ⟨ht'.1, h₂⟩).1, es.trans et.symm⟩

/-- Shifted total energy. -/
noncomputable def W (E Y : ℝ → ℝ) (k s : ℝ) : ℝ := E s + (Y s + k)^2/2

private theorem rise_right {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hp : ∀ᶠ t in 𝓝[>] x, 0 < deriv f t) : ∀ᶠ t in 𝓝[>] x, f x < f t := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  have hm := strictMonoOn_of_deriv_pos (convex_Icc x u) hf.continuousOn
    (by rwa [interior_Icc])
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  exact hm ⟨le_rfl, hu.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1

private theorem rise_left {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ}
    (hp : ∀ᶠ t in 𝓝[<] x, 0 < deriv f t) : ∀ᶠ t in 𝓝[<] x, f t < f x := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hp
  have hm := strictMonoOn_of_deriv_pos (convex_Icc u x) hf.continuousOn
    (by rwa [interior_Icc])
  filter_upwards [Ioo_mem_nhdsLT hu] with t ht
  exact hm ⟨ht.1.le, ht.2.le⟩ ⟨hu.le, le_rfl⟩ ht.2

/-- The second minimum is strictly lower. -/
theorem lower_minimum {E Y : ℝ → ℝ} (he : Continuous E) (hy : Continuous Y)
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (up : StrictMonoOn Y (Icc a b)) (down : StrictAntiOn Y (Icc b c))
    (lo : ∀ q ∈ Icc a b, E c ≤ E q)
    (top : ∃ k, (∀ᶠ s in 𝓝[<] b, 0 < deriv (W E Y k) s) ∧
      (∀ᶠ t in 𝓝[>] b, 0 < deriv (W E Y k) t))
    (contact : ∀ q ∈ Ico a b, ∀ t ∈ Ioc b c, Y q = Y t → E q = E t →
      ∃ k, (∀ᶠ s in 𝓝[>] q, 0 < deriv (W E Y k) s) ∧
        (∀ᶠ s in 𝓝[<] t, 0 < deriv (W E Y k) s)) : Y c < Y a := by
  by_contra! hca
  have hw (k : ℝ) : Continuous (W E Y k) := by unfold W; fun_prop
  have h₁ : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have h₂ : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
  obtain ⟨k, hk, hk'⟩ := top
  have hright : ∀ᶠ t in 𝓝[>] b, (t ∈ Ioo b c ∧ W E Y k b < W E Y k t) ∧ -Y b < -Y t := by
    filter_upwards [Ioo_mem_nhdsGT hbc, rise_right (hw k) hk'] with t ht hr
    exact ⟨⟨ht, hr⟩, neg_lt_neg (down h₂ ⟨ht.1.le, ht.2.le⟩ ht.1)⟩
  have hleft : ∀ᶠ t in 𝓝[<] b, (t ∈ Ioo a b ∧ W E Y k t < W E Y k b) ∧ -Y b < -Y t := by
    filter_upwards [Ioo_mem_nhdsLT hab, rise_left (hw k) hk] with t ht hl
    exact ⟨⟨ht, hl⟩, neg_lt_neg (up ⟨ht.1.le, ht.2.le⟩ h₁ ht.2)⟩
  obtain ⟨v, u, ⟨hv, hv'⟩, ⟨hu, hu'⟩, h⟩ := common_level hy.neg rfl hright hleft
  have huv : Y u = Y v := (neg_inj.mp h).symm
  have heuv : E u < E v := by
    unfold W at hv' hu'
    rw [huv] at hu'
    linarith only [hu', hv']
  -- Minimize the return time among pairs violating the strict ordering.
  let K := Icc a b ×ˢ Icc v c
  let S := K ∩ {p : ℝ × ℝ | Y p.1 = Y p.2} ∩ {p | E p.2 ≤ E p.1}
  have hs : IsCompact S :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (hy.comp continuous_fst) (hy.comp continuous_snd))).inter_right
      (isClosed_le (he.comp continuous_snd) (he.comp continuous_fst))
  have hn : S.Nonempty := by
    have hyc : Y c < Y b := down h₂ ⟨hbc.le, le_rfl⟩ hbc
    obtain ⟨q, hq, heq⟩ := intermediate_value_Icc hab.le hy.continuousOn ⟨hca, hyc.le⟩
    exact ⟨(q, c), ⟨⟨hq, hv.2.le, le_rfl⟩, heq⟩, lo q hq⟩
  obtain ⟨⟨q, t⟩, ⟨⟨⟨hq, ht⟩, hqt⟩, hE⟩, hmin⟩ :=
    hs.exists_isMinOn hn continuous_snd.continuousOn
  change q ∈ Icc a b at hq
  change t ∈ Icc v c at ht
  change Y q = Y t at hqt
  change E t ≤ E q at hE
  have hvt : v < t := ht.1.lt_of_ne fun heq => by
    have hequ : u = q := up.injOn ⟨hu.1.le, hu.2.le⟩ hq
      (huv.trans ((congrArg Y heq).trans hqt.symm))
    rw [heq, hequ] at heuv
    exact heuv.not_ge hE
  have hbt := hv.1.trans hvt
  have hqb : q < b := hq.2.lt_of_ne fun heq =>
    (down h₂ ⟨hbt.le, ht.2⟩ hbt).ne (hqt.symm.trans (congrArg Y heq))
  have earlier {P Q : ℝ → Prop} (hq' : ∀ᶠ s in 𝓝[>] q, P s) (ht' : ∀ᶠ s in 𝓝[<] t, Q s) :
      ∃ i j, P i ∧ Q j ∧ Y i = Y j ∧ E i < E j := by
    have hl : ∀ᶠ s in 𝓝[>] q, (P s ∧ s ∈ Icc a b) ∧ Y q < Y s := by
      filter_upwards [hq', Ioo_mem_nhdsGT hqb] with s hp hs
      have hm : s ∈ Icc a b := ⟨hq.1.trans hs.1.le, hs.2.le⟩
      exact ⟨⟨hp, hm⟩, up hq hm hs.1⟩
    have hr : ∀ᶠ s in 𝓝[<] t, (Q s ∧ s ∈ Ioo v t) ∧ Y t < Y s := by
      filter_upwards [ht', Ioo_mem_nhdsLT hvt] with s hp hs
      exact ⟨⟨hp, hs⟩, down ⟨(hv.1.trans hs.1).le, hs.2.le.trans ht.2⟩ ⟨hbt.le, ht.2⟩ hs.2⟩
    obtain ⟨i, j, ⟨hP, hi⟩, ⟨hQ, hj⟩, heq⟩ := common_level hy hqt hl hr
    refine ⟨i, j, hP, hQ, heq, ?_⟩
    by_contra! he
    exact hj.2.not_ge (hmin (show (i, j) ∈ S from ⟨⟨⟨hi, hj.1.le, hj.2.le.trans ht.2⟩, heq⟩, he⟩))
  rcases hE.lt_or_eq with hlt | heq
  · obtain ⟨e, hte, heq⟩ := exists_between hlt
    obtain ⟨i, j, hi, hj, _, hij⟩ := earlier
      ((continuousAt_const.eventually_lt he.continuousAt heq).filter_mono nhdsWithin_le_nhds)
      ((he.continuousAt.eventually_lt continuousAt_const hte).filter_mono nhdsWithin_le_nhds)
    exact (hi.trans (hij.trans hj)).false
  · obtain ⟨k, hk, hk'⟩ := contact q ⟨hq.1, hqb⟩ t ⟨hbt, ht.2⟩ hqt heq.symm
    obtain ⟨i, j, hi, hj, hyij, hij⟩ := earlier (rise_right (hw k) hk) (rise_left (hw k) hk')
    unfold W at hi hj
    rw [hqt, hyij, ← heq] at hi
    linarith only [hi, hj, hij]


private theorem right_pos {f : ℝ → ℝ} {a : ℝ} (ha : f a = 0) (hd : 0 < deriv f a) :
    ∀ᶠ t in 𝓝[>] a, 0 < f t := by
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos hd ha
  filter_upwards [eventually_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht he
  rw [sign_pos (sub_pos.mpr ht)] at he
  exact sign_eq_one_iff.mp he

/-- The next zero after an upward crossing is a downward crossing if
all zeros are regular. -/
theorem next_down {f : ℝ → ℝ} {T a : ℝ} (hf : Continuous f)
    (hT : 0 < T) (hp : Function.Periodic f T)
    (hn : ∀ t, f t = 0 → deriv f t ≠ 0) (ha : f a = 0) (hd : 0 < deriv f a) :
    ∃ b, a < b ∧ f b = 0 ∧ deriv f b < 0 ∧ ∀ t ∈ Ioo a b, 0 < f t := by
  have ha' : a < a + T := lt_add_of_pos_right a hT
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((right_pos ha hd).and (show ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a (a + T) from Ioo_mem_nhdsGT ha'))
  have hfu := hu' ⟨hu, le_rfl⟩
  let S := Icc u (a + T) ∩ f ⁻¹' {0}
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hne : S.Nonempty := ⟨a + T, ⟨hfu.2.2.le, le_rfl⟩, (hp a).trans ha⟩
  obtain ⟨b, ⟨hb, hb'⟩, hm⟩ := hc.exists_isLeast hne
  change f b = 0 at hb'
  have hab := hu.trans_le hb.1
  have hmid : ∀ t ∈ Ioo a b, 0 < f t := by
    intro t ht
    rcases le_total t u with htu | hut
    · exact (hu' ⟨ht.1, htu⟩).1
    by_contra! h
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hut hf.continuousOn ⟨h, hfu.1.le⟩
    exact (hs.2.trans_lt ht.2).not_ge (hm ⟨⟨hs.1, (hs.2.trans ht.2.le).trans hb.2⟩, hs'⟩)
  refine ⟨b, hab, hb', ?_, hmid⟩
  rcases lt_or_gt_of_ne (hn b hb') with h | h
  · exact h
  have he := eventually_nhdsWithin_sign_eq_of_deriv_pos h hb'
  obtain ⟨t, ht, he⟩ := ((show ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b from Ioo_mem_nhdsLT hab).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  rw [sign_pos (hmid t ht), sign_neg (sub_neg.mpr ht.2)] at he
  contradiction

/-- Comparison on a periodic trajectory. Here `y` is signed distance in
position from the equilibrium, `Y = v - M(y)`, `A = M(y)`, `E = H(y)`,
and `V` is the restoring force times the positive clock rate. -/
theorem exclude {y Y A E V : ℝ → ℝ} {T A₀ E₀ : ℝ}
    (hT : 0 < T) (py : Function.Periodic y T) (pY : Function.Periodic Y T)
    (hy : Continuous y) (hA : Continuous A) (hE : Continuous E)
    (hn : ∀ s, y s = 0 → deriv y s ≠ 0)
    (hv : ∀ s, y s ≠ 0 → 0 < y s * V s)
    (he : ∀ s, y s = 0 → E s = E₀) (he' : ∀ s, y s ≠ 0 → E₀ < E s)
    (hd : ∀ s, HasDerivAt Y (-V s) s)
    (hw : ∀ k s, deriv (W E Y k) s = V s * (A s - k))
    (hlocal : ∀ t, y t = 0 → ∀ᶠ s in 𝓝 t, y s ≠ 0 → 0 < V s * (A s - A₀))
    (horder : ∀ s t, y s < 0 → 0 < y t → E s = E t → A s < A t) : False := by
  have hY := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hc : IsCompact (range Y) := by
    rw [← pY.image_Icc hT 0]
    exact isCompact_Icc.image hY
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hc.exists_isLeast (range_nonempty Y)
  have hmin : IsLocalMin Y a := Eventually.of_forall fun t => ha (mem_range_self t)
  have hva := neg_eq_zero.mp (hmin.hasDerivAt_eq_zero (hd a))
  have hya : y a = 0 := by
    by_contra h
    have := hv a h
    rw [hva, mul_zero] at this
    exact lt_irrefl _ this
  have hp {s : ℝ} (h : 0 < y s) : 0 < V s := pos_of_mul_pos_right (hv s h.ne') h.le
  have hm {s : ℝ} (h : y s < 0) : V s < 0 := neg_of_mul_pos_right (hv s h.ne) h.le
  have anti {b c : ℝ} (h : ∀ s ∈ Ioo b c, 0 < y s) : StrictAntiOn Y (Icc b c) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc b c) hY.continuousOn
    rw [interior_Icc]
    intro s hs
    rw [(hd s).deriv]
    exact neg_neg_of_pos (hp (h s hs))
  have hda : deriv y a < 0 := by
    rcases lt_or_gt_of_ne (hn a hya) with h | h
    · exact h
    obtain ⟨b, hab, _, _, hpos⟩ := next_down hy hT py hn hya h
    exact ((anti hpos ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).not_ge (ha (mem_range_self b))).elim
  have hup : ∃ b, a < b ∧ y b = 0 ∧ 0 < deriv y b ∧ ∀ s ∈ Ioo a b, y s < 0 := by
    have h := next_down (f := fun s => -y s) (a := a) hy.neg hT
      (fun s => congrArg Neg.neg (py s)) (by simpa using hn)
      (by simpa using hya) (by simpa using hda)
    simpa using h
  obtain ⟨b, hab, hyb, hdb, neg⟩ := hup
  obtain ⟨c, hbc, hyc, _, pos⟩ := next_down hy hT py hn hyb hdb
  have mono : StrictMonoOn Y (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hY.continuousOn
    rw [interior_Icc]
    intro s hs
    rw [(hd s).deriv]
    exact neg_pos.mpr (hm (neg s hs))
  apply (ha (mem_range_self c)).not_gt
  refine lower_minimum hE hY hab hbc mono (anti pos) ?_ ?_ ?_
  · intro q _
    rw [he c hyc]
    by_cases h : y q = 0
    · exact (he q h).ge
    · exact (he' q h).le
  · refine ⟨A₀, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT hab, (hlocal b hyb).filter_mono nhdsWithin_le_nhds] with s hs h
      rw [hw]; exact h (neg s hs).ne
    · filter_upwards [Ioo_mem_nhdsGT hbc, (hlocal b hyb).filter_mono nhdsWithin_le_nhds] with s hs h
      rw [hw]; exact h (pos s hs).ne'
  · intro q hq t ht _ heq
    rcases hq.1.eq_or_lt with rfl | haq
    · have hyt : y t = 0 := by
        by_contra h
        exact (he' t h).ne ((he a hya).symm.trans heq)
      refine ⟨A₀, ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsGT hab, (hlocal a hya).filter_mono nhdsWithin_le_nhds] with s hs h
        rw [hw]; exact h (neg s hs).ne
      · filter_upwards [Ioo_mem_nhdsLT ht.1, (hlocal t hyt).filter_mono nhdsWithin_le_nhds] with s hs h
        rw [hw]; exact h (pos s ⟨hs.1, hs.2.trans_le ht.2⟩).ne'
    have hq' := neg q ⟨haq, hq.2⟩
    have htc : t < c := ht.2.lt_of_ne fun h =>
      (he' q hq'.ne).ne' (heq.trans ((congrArg E h).trans (he c hyc)))
    obtain ⟨k, h₁, h₂⟩ := exists_between (horder q t hq' (pos t ⟨ht.1, htc⟩) heq)
    refine ⟨k, ?_, ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT hq.2,
        (hA.continuousAt.eventually_lt continuousAt_const h₁).filter_mono nhdsWithin_le_nhds]
        with s hs h
      rw [hw]
      exact mul_pos_of_neg_of_neg (hm (neg s ⟨haq.trans hs.1, hs.2⟩)) (sub_neg.mpr h)
    · filter_upwards [Ioo_mem_nhdsLT ht.1,
        (continuousAt_const.eventually_lt hA.continuousAt h₂).filter_mono nhdsWithin_le_nhds]
        with s hs h
      rw [hw]
      exact mul_pos (hp (pos s ⟨hs.1, hs.2.trans htc⟩)) (sub_pos.mpr h)

end FourCycles.Paired
