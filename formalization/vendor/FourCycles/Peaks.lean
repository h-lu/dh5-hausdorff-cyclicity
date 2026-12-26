module

public import FourCycles.Paired
public import FourCycles.Disk
public import FourCycles.FirstHit

@[expose] public section

/-!
# One minimum and one maximum in a radial projection

Starting at a global minimum, follow the height until the first peak.
The rising velocity graph from this arc is an upper barrier against
reaching a higher peak. Equality of height and velocity identifies
the same phase point, so the trajectory then repeats. Negation gives
the corresponding result for a falling arc.
-/

namespace FourCycles

open Filter Set
open scoped Topology

variable {F : Field}

theorem Loop.period_of_hit (L : Loop F) {a b : ℝ} (he : L.z b = L.z a) :
    Function.Periodic L.z (b - a) := by
  have h := (L.ode.shift (b-a)).unique L.ode (a := a) (by simpa using he)
  exact congrFun h

namespace Peaks

variable {f g : ℝ → ℝ} {a b T : ℝ}

private theorem falls {t : ℝ} (hf : ∀ s, HasDerivAt f (g s) s)
    (h : ∀ᶠ s in 𝓝[>] t, g s < 0) : ∀ᶠ s in 𝓝[>] t, f s < f t := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hm : StrictAntiOn f (Icc t u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc t u)
      (fun v _ => (hf v).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun v hv => (hf v).deriv.symm ▸ hs hv
  filter_upwards [Ioo_mem_nhdsGT hu] with v hv
  exact hm ⟨le_rfl, hu.le⟩ ⟨hv.1.le, hv.2.le⟩ hv.1

/-- At a turn the sign of the acceleration is determined by the extremum. -/
theorem at_min {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (hm : IsLocalMin f t)
    (hn : deriv (deriv f) t ≠ 0) : 0 < deriv (deriv f) t := by
  rcases lt_or_gt_of_ne hn with h | h
  · have hm' := isLocalMax_of_deriv_deriv_neg h hm.deriv_eq_zero hf
    have he : f =ᶠ[𝓝 t] fun _ => f t := by
      filter_upwards [hm, hm'] with s hs hs'
      exact le_antisymm hs' hs
    rw [he.deriv.deriv_eq] at h
    simp at h
  · exact h

theorem next_peak (hf : ∀ s, HasDerivAt f (g s) s) (hg : Continuous g)
    (hp : Function.Periodic f T) (hg' : Function.Periodic g T) (hT : 0 < T)
    (hn : ∀ s, g s = 0 → deriv g s ≠ 0)
    (hu : ∀ s t, f s = f t → g s = g t →
      Function.Periodic f (s-t) ∧ Function.Periodic g (s-t))
    (ha : ∀ s, f a ≤ f s) :
    ∃ b, a < b ∧ (∀ s, f s ≤ f b) ∧ ∀ t ∈ Ioo a b, 0 < g t := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hd : deriv f = g := funext fun s => (hf s).deriv
  have hm : IsLocalMin f a := Eventually.of_forall ha
  have h₀ := hm.hasDerivAt_eq_zero (hf a)
  have hv : 0 < deriv g a := by
    rw [← hd]
    exact at_min hc.continuousAt hm (by rw [hd]; exact hn a h₀)
  obtain ⟨b, hab, hb, hb', mid⟩ := Paired.next_down hg hT hg' hn h₀ hv
  have mono : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hc.continuousOn
    rwa [interior_Icc, hd]
  have sign (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ g t := by
    rcases ht.1.eq_or_lt with rfl | hl
    · exact h₀.ge
    rcases ht.2.eq_or_lt with rfl | hr
    · exact hb.ge
    exact (mid t ⟨hl, hr⟩).le
  let S := {t | ∃ u ∈ Icc a b, f u = f t ∧ g t ≤ g u}
  have closed : IsClosed (S ∩ Icc a (a+T)) := by
    let K := (Icc a b ×ˢ Icc a (a+T)) ∩ {p : ℝ × ℝ | f p.1 = f p.2} ∩ {p | g p.2 ≤ g p.1}
    have hk : IsCompact K :=
      ((isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd))).inter_right
        (isClosed_le (hg.comp continuous_snd) (hg.comp continuous_fst))
    have heq : S ∩ Icc a (a+T) = Prod.snd '' K := by
      ext t
      constructor
      · rintro ⟨⟨u, hu, he, hl⟩, ht⟩
        exact ⟨(u,t), ⟨⟨⟨hu,ht⟩,he⟩,hl⟩,rfl⟩
      · rintro ⟨⟨u,t⟩, ⟨⟨⟨hu,ht⟩,he⟩,hl⟩, rfl⟩
        exact ⟨⟨u,hu,he,hl⟩,ht⟩
    rw [heq]
    exact (hk.image continuous_snd).isClosed
  have finish (t : ℝ) (hft : f t ≤ f b) (hgt : ∀ᶠ v in 𝓝[>] t, g v < 0) : S ∈ 𝓝[>] t := by
    filter_upwards [hgt, falls hf hgt] with v hgv hfv
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab.le hc.continuousOn ⟨ha v, hfv.le.trans hft⟩
    exact ⟨u, hu, he, hgv.le.trans (sign u hu)⟩
  have advance (t : ℝ) (ht : t ∈ S) : S ∈ 𝓝[>] t := by
    obtain ⟨u, hui, he, hle⟩ := ht
    have hft := he.symm.le.trans (mono.monotoneOn hui ⟨hab.le, le_rfl⟩ hui.2)
    rcases hle.eq_or_lt with heq | hlt
    · obtain ⟨hpf, hpg⟩ := hu u t he heq.symm
      rcases hui.2.eq_or_lt with hu' | hub
      · subst u
        apply finish t hft
        have hh := eventually_nhdsWithin_sign_eq_of_deriv_neg hb' hb
        have hc' : Tendsto (fun v => v + (b-t)) (𝓝 t) (𝓝 b) := by
          simpa using! ((continuous_id.add continuous_const).tendsto t :
            Tendsto (fun v => v + (b-t)) (𝓝 t) (𝓝 (t+(b-t))))
        filter_upwards [eventually_mem_nhdsWithin, (hc'.eventually hh).filter_mono nhdsWithin_le_nhds]
          with v hv hh
        have hv' : b - (v + (b-t)) < 0 := by change t < v at hv; linarith
        rw [hpg, sign_neg hv'] at hh
        exact sign_eq_neg_one_iff.mp hh
      · filter_upwards [Ioo_mem_nhdsGT (show t < t + (b-u) by linarith)] with v hv
        exact ⟨v + (u-t), ⟨by linarith [hui.1, hv.1], by linarith [hv.2]⟩, hpf v, (hpg v).ge⟩
    by_cases hneg : g t < 0
    · exact finish t hft ((hg.continuousAt.eventually_lt continuousAt_const hneg).filter_mono
        nhdsWithin_le_nhds)
    have hgpos := (le_of_not_gt hneg).trans_lt hlt
    have hu₁ : a < u := hui.1.lt_of_ne fun he => hgpos.ne' (he ▸ h₀)
    have hu₂ : u < b := hui.2.lt_of_ne fun he => hgpos.ne' (he ▸ hb)
    obtain ⟨r, htr, hru⟩ := exists_between hlt
    have hn' : ∀ᶠ x in 𝓝 (f t), ∃ v ∈ Icc a b, f v = x ∧ r < g v := by
      have hs := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (x := u) (Eventually.of_forall hf) hg.continuousAt
      rw [← he, ← hs.map_nhds_eq hgpos.ne', eventually_map]
      filter_upwards [Ioo_mem_nhds hu₁ hu₂, continuousAt_const.eventually_lt hg.continuousAt hru]
        with v hv hgt
      exact ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl, hgt⟩
    apply nhdsWithin_le_nhds
    filter_upwards [hc.continuousAt.eventually hn', hg.continuousAt.eventually_lt continuousAt_const htr]
      with s hs ht
    obtain ⟨v, hv, he, hg⟩ := hs
    exact ⟨v, hv, he, (ht.trans hg).le⟩
  have hall := closed.Icc_subset_of_forall_mem_nhdsWithin ⟨a, ⟨le_rfl, hab.le⟩, rfl, le_rfl⟩
    (fun t ht => advance t ht.1)
  refine ⟨b, hab, ?_, mid⟩
  intro s
  obtain ⟨t, ht, he⟩ := hp.exists_mem_Ioc hT s a
  obtain ⟨u, hu, he', _⟩ := hall ⟨ht.1.le, ht.2⟩
  exact (he.trans he'.symm).le.trans (mono.monotoneOn hu ⟨hab.le, le_rfl⟩ hu.2)

end Peaks

namespace Frame

variable (B : Frame) (L : Loop F)

/-- Monotone arcs between the extreme heights. The last hit is the
same phase point as the first. -/
structure Span where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : a < b
  bc : b < c
  lo : ∀ t, B.y (L.z a) ≤ B.y (L.z t)
  hi : ∀ t, B.y (L.z t) ≤ B.y (L.z b)
  up : ∀ t ∈ Ioo a b, 0 < B.y (F.eval (L.z t))
  down : ∀ t ∈ Ioo b c, B.y (F.eval (L.z t)) < 0
  closed : L.z c = L.z a

theorem nonempty_span (hB : F.T B.v = 0) : Nonempty (B.Span L) := by
  let f := fun t => B.y (L.z t)
  let g := fun t => B.y (F.eval (L.z t))
  have hf (t : ℝ) : HasDerivAt f (g t) t := B.y_deriv L t
  have he : deriv f = g := funext fun t => (hf t).deriv
  have hg : Continuous g := B.y_cont.comp (F.smooth.continuous.comp L.continuous)
  have pf : Function.Periodic f L.T := fun t => congrArg B.y (L.per t)
  have pg : Function.Periodic g L.T := fun t => congrArg (B.y ∘ F.eval) (L.per t)
  have hn (s : ℝ) (hs : g s = 0) : deriv g s ≠ 0 := by
    obtain ⟨h, h'⟩ := B.turn_acceleration hB L rfl hs
    rw [← he]
    exact h.trans_ne h'
  have hit (s t : ℝ) (hs : f s = f t) (ht : g s = g t) : L.z s = L.z t := by
    have h := B.normal_eq F (show B.y (L.z s) = B.y (L.z t) from hs)
    rw [hB, zero_mul, add_zero, ← B.slope_eq hB] at h
    have h₀ : B.slope F (B.y (L.z t)) * (B.x (L.z s) - B.x (L.z t)) = 0 := by
      unfold g at ht
      linarith only [h, ht]
    exact B.point_eq (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (B.slope_ne hB L t))) hs
  have hu (s t : ℝ) (hs : f s = f t) (ht : g s = g t) :
      Function.Periodic f (s - t) ∧ Function.Periodic g (s - t) := by
    have h := L.period_of_hit (hit s t hs ht)
    exact ⟨fun u => congrArg B.y (h u), fun u => congrArg (B.y ∘ F.eval) (h u)⟩
  obtain ⟨a, ha⟩ := Loop_min L _ B.y_cont
  obtain ⟨b, hab, hb, hp⟩ := Peaks.next_peak hf hg pf pg L.pos hn hu ha
  have next := Peaks.next_peak (f := fun t => -f t) (g := fun t => -g t)
    (a := b) (fun t => (hf t).neg) hg.neg
    (fun t => congrArg Neg.neg (pf t)) (fun t => congrArg Neg.neg (pg t)) L.pos
    (by simpa using hn) (by
      intro s t hs ht
      obtain ⟨h₁, h₂⟩ := hu s t (neg_inj.mp hs) (neg_inj.mp ht)
      exact ⟨fun u => congrArg Neg.neg (h₁ u), fun u => congrArg Neg.neg (h₂ u)⟩)
    (fun s => neg_le_neg (hb s))
  simp only [neg_le_neg_iff, neg_pos] at next
  obtain ⟨c, hbc, hc, hn⟩ := next
  have h₀ := (show IsLocalMin f a from Eventually.of_forall ha).hasDerivAt_eq_zero (hf a)
  have h₁ := (show IsLocalMin f c from Eventually.of_forall hc).hasDerivAt_eq_zero (hf c)
  exact ⟨⟨a,b,c,hab,hbc,ha,hb,hp,hn,hit c a (le_antisymm (hc a) (ha c)) (h₁.trans h₀.symm)⟩⟩

namespace Span

variable {B L} (s : B.Span L)

theorem min : IsLocalMin (fun t => B.y (L.z t)) s.a := Eventually.of_forall s.lo
theorem max : IsLocalMax (fun t => B.y (L.z t)) s.b := Eventually.of_forall s.hi
theorem bottom : B.y (F.eval (L.z s.a)) = 0 := s.min.hasDerivAt_eq_zero (B.y_deriv L s.a)
theorem top : B.y (F.eval (L.z s.b)) = 0 := s.max.hasDerivAt_eq_zero (B.y_deriv L s.b)
theorem periodic : Function.Periodic L.z (s.c - s.a) := L.period_of_hit s.closed

theorem mono : StrictMonoOn (fun t => B.y (L.z t)) (Icc s.a s.b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc s.a s.b) (B.y_cont.comp L.continuous).continuousOn
  rw [interior_Icc]
  exact fun t ht => (B.y_deriv L t).deriv.symm ▸ s.up t ht

theorem anti : StrictAntiOn (fun t => B.y (L.z t)) (Icc s.b s.c) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc s.b s.c) (B.y_cont.comp L.continuous).continuousOn
  rw [interior_Icc]
  exact fun t ht => (B.y_deriv L t).deriv.symm ▸ s.down t ht

theorem strict : B.y (L.z s.a) < B.y (L.z s.b) := s.mono ⟨le_rfl, s.ab.le⟩ ⟨s.ab.le, le_rfl⟩ s.ab

theorem bottom_force (h : F.T B.v = 0) : 0 < B.turnAccel F (B.y (L.z s.a)) := by
  obtain ⟨he, hn⟩ := B.turn_acceleration h L rfl s.bottom
  rw [← he]
  exact Peaks.at_min (B.y_deriv L s.a).continuousAt s.min (he.trans_ne hn)

theorem top_force (h : F.T B.v = 0) : B.turnAccel F (B.y (L.z s.b)) < 0 := by
  obtain ⟨he, hn⟩ := B.turn_acceleration h L rfl s.top
  rw [← he]
  have hn' := he.trans_ne hn
  simpa using Peaks.at_min (B.y_deriv L s.b).continuousAt.neg s.max.neg (by simpa using hn')

end Span
end Frame
end FourCycles
