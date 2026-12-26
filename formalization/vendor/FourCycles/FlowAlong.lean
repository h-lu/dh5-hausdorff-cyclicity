module

public import FourCycles.Flow
public import FourCycles.FirstHit

@[expose] public section

/-!
# Analytic dependence along a finite arc

A reference trajectory is required only on the given compact time interval.
Short analytic solutions agree on their overlap by ODE uniqueness, giving a
common time interval for all nearby initial points and field coefficients.
-/

open Filter Set
open scoped Topology ContDiff

namespace FourCycles.Flow

noncomputable section

private abbrev Family := Data × ℝ → Plane

private def Regular (f : Family) (p : Data) (t : ℝ) : Prop :=
  AnalyticAt ℝ f (p, t) ∧ HasDerivAt (fun s => f (p, s)) ((field p.1).eval (f (p, t))) t

private theorem Regular.congr {f g : Family} {p : Data} {t : ℝ}
    (hf : Regular f p t) (h : g =ᶠ[𝓝 (p, t)] f) : Regular g p t := by
  have he : (fun s => g (p, s)) =ᶠ[𝓝 t] (fun s => f (p, s)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually h
  refine ⟨(hf.1.contDiffAt (n := ω) |>.congr_of_eventuallyEq h).analyticAt, ?_⟩
  rw [h.eq_of_nhds]
  exact hf.2.congr_of_eventuallyEq he

private def Span (d : Data) (b : ℝ) : Prop :=
  ∃ f : Family, ∃ U ∈ 𝓝 d, ∃ δ > (0 : ℝ), ∀ p ∈ U, f (p, 0) = p.2 ∧
    ∀ t ∈ Ioo (-δ) (b + δ), Regular f p t

private theorem span_zero (d : Data) : Span d 0 := by
  obtain ⟨f, U, hU, δ, hδ, hf⟩ := analytic_local d
  exact ⟨f, U, hU, δ, hδ, by simpa only [zero_add, Regular] using hf⟩

private def restart (f : Family) (a : ℝ) (p : Data) : Data := (p.1, f (p, a))
private def tailFlow (f g : Family) (a : ℝ) (q : Data × ℝ) :=
  g (restart f a q.1, q.2 - a)

private theorem restart_smooth {f : Family} {p : Data} {a : ℝ} (hf : Regular f p a) :
    ContDiffAt ℝ ω (restart f a) p := by
  have h : ContDiffAt ℝ ω (fun q : Data => (q, a)) p := by fun_prop
  exact contDiffAt_fst.prodMk (hf.1.contDiffAt.comp p h)

private theorem tail_regular {f g : Family} {p : Data} {a t : ℝ}
    (hf : Regular f p a) (hg : Regular g (restart f a p) (t - a)) :
    Regular (tailFlow f g a) p t := by
  have h : ContDiffAt ℝ ω (fun q : Data × ℝ => (restart f a q.1, q.2 - a)) (p, t) :=
    ((restart_smooth hf).comp (p, t) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  refine ⟨(hg.1.contDiffAt.comp (p, t) h).analyticAt, ?_⟩
  have hd := hg.2.scomp t ((hasDerivAt_id t).sub_const a)
  rw [one_smul] at hd
  exact hd

/-- Extend an analytic family up to the end of a nearby local chart. -/
private theorem span_extend {d : Data} {z : ℝ → Plane} {a b ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (he : b < a + ε) (h₀ : z 0 = d.2)
    (hz : ∀ t ∈ Icc 0 a, HasDerivAt z ((field d.1).eval (z t)) t)
    (hf : Span d a) {g : Family} {V : Set Data} (hV : V ∈ 𝓝 (d.1, z a))
    (hg : ∀ p ∈ V, g (p, 0) = p.2 ∧ ∀ t ∈ Ioo (-ε) ε, Regular g p t) :
    Span d b := by
  obtain ⟨f, U, hU, η, hη, hf⟩ := hf
  have hd : d ∈ U := mem_of_mem_nhds hU
  have he' : 0 < ε := by linarith
  have ha' : a ∈ Ioo (-η) (a + η) := by constructor <;> linarith
  have hfa : f (d, a) = z a := by
    apply Field.segment_unique (F := field d.1) (f := fun t => f (d, t))
      _ hz ((hf d hd).1.trans h₀.symm) ⟨ha, le_rfl⟩
    intro t ht
    exact ((hf d hd).2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2
  let W := interior (U ∩ (restart f a) ⁻¹' V)
  have hW : W ∈ 𝓝 d := by
    have hv' : V ∈ 𝓝 (restart f a d) := by simpa only [restart, hfa] using hV
    exact interior_mem_nhds.mpr (inter_mem hU
      ((restart_smooth ((hf d hd).2 a ha')).continuousAt.preimage_mem_nhds hv'))
  have hreg (p : Data) (hp : p ∈ W) (t : ℝ) (ht : t ∈ Ioo (a - ε) (a + ε)) :
      Regular (tailFlow f g a) p t := by
    obtain ⟨hp', hv⟩ := interior_subset hp
    exact tail_regular ((hf p hp').2 a ha')
      ((hg _ hv).2 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hagree (p : Data) (hp : p ∈ W) (t : ℝ) (hat : a ≤ t)
      (ht : t < a + η) (ht' : t < a + ε) : tailFlow f g a (p, t) = f (p, t) := by
    obtain ⟨hp', hv⟩ := interior_subset hp
    have hstart : tailFlow f g a (p, a) = f (p, a) := by
      simpa only [tailFlow, sub_self, restart] using (hg _ hv).1
    apply Field.segment_unique (F := field p.1) (f := fun s => tailFlow f g a (p, s))
      (g := fun s => f (p, s)) _ _ hstart ⟨hat, le_rfl⟩
    · intro s hs
      exact (hreg p hp s ⟨by linarith [hs.1], hs.2.trans_lt ht'⟩).2
    · intro s hs
      exact ((hf p hp').2 s ⟨ha'.1.trans_le hs.1, hs.2.trans_lt ht⟩).2
  let k := fun q : Data × ℝ => if q.2 ≤ a then f q else tailFlow f g a q
  let δ := min η (a + ε - b)
  have hδ : 0 < δ := lt_min hη (sub_pos.mpr he)
  refine ⟨k, W, hW, δ, hδ, ?_⟩
  intro p hp
  have hp' : p ∈ U := (interior_subset hp).1
  refine ⟨by simpa only [k, ite_eq_left ha] using (hf p hp').1, ?_⟩
  intro t ht
  have htlo : -η < t := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1
  have hthi : t < a + ε := by
    have : δ ≤ a + ε - b := min_le_right _ _
    linarith [ht.2]
  by_cases hta : t ≤ a
  · have htη : t < a + η := hta.trans_lt ha'.2
    apply ((hf p hp').2 t ⟨htlo, htη⟩).congr
    filter_upwards [prod_mem_nhds (isOpen_interior.mem_nhds hp)
      (Iio_mem_nhds (lt_min htη hthi))] with q hq
    rcases q with ⟨q, s⟩
    unfold k
    split
    · rfl
    · rename_i hs
      exact hagree q hq.1 s (le_of_not_ge hs) (lt_of_lt_of_le hq.2 (min_le_left _ _))
        (lt_of_lt_of_le hq.2 (min_le_right _ _))
  · apply (hreg p hp t ⟨by linarith, hthi⟩).congr
    filter_upwards [prod_mem_nhds (univ_mem : Set.univ ∈ 𝓝 p) (Ioi_mem_nhds (lt_of_not_ge hta))] with q hq
    exact ite_eq_right (not_le.mpr hq.2)

private theorem span_compact {d : Data} {T : ℝ} (hT : 0 ≤ T) {z : ℝ → Plane}
    (h₀ : z 0 = d.2) (hz : ∀ t ∈ Icc 0 T, HasDerivAt z ((field d.1).eval (z t)) t) :
    Span d T := by
  let A := {t : ℝ | t ∈ Icc 0 T ∧ Span d t}
  have h0 : 0 ∈ A := ⟨⟨le_rfl, hT⟩, span_zero d⟩
  have hA : A.Nonempty := ⟨0, h0⟩
  have hbound : BddAbove A := ⟨T, fun _ h => h.1.2⟩
  let b := sSup A
  have hb : b ∈ Icc 0 T := ⟨le_csSup hbound h0, csSup_le hA (fun _ h => h.1.2)⟩
  obtain ⟨g, V, hV, ε, he, hg⟩ := analytic_local (d.1, z b)
  have hcont : ContinuousAt (fun s => (d.1, z s)) b :=
    continuousAt_const.prodMk (hz b hb).continuousAt
  have hnear : ∀ᶠ a in 𝓝 b, V ∈ 𝓝 (d.1, z a) ∧ b - ε / 2 < a := by
    filter_upwards [hcont.preimage_mem_nhds (interior_mem_nhds.mpr hV),
      Ioi_mem_nhds (show b - ε / 2 < b by linarith)] with a ha ha'
    exact ⟨mem_interior_iff_mem_nhds.mp ha, ha'⟩
  obtain ⟨l, u, hbu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨a, ha, hla⟩ := exists_lt_of_lt_csSup hA hbu.1
  have hab : a ≤ b := le_csSup hbound ha
  obtain ⟨hVa, hba⟩ := hlu ⟨hla, hab.trans_lt hbu.2⟩
  let c := min T (b + ε / 2)
  have hbc : b ≤ c := le_min hb.2 (by linarith)
  have hc : Span d c := by
    have hca : c < a + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact span_extend ha.1.1 (hab.trans hbc) hca h₀
      (fun t ht => hz t ⟨ht.1, ht.2.trans ha.1.2⟩) ha.2 hVa hg
  have hcb : c ≤ b := le_csSup hbound (show c ∈ A from ⟨⟨hb.1.trans hbc, min_le_left _ _⟩, hc⟩)
  have hct : c = T := by
    apply min_eq_left
    by_contra! hn
    rw [show c = b + ε / 2 from min_eq_right hn.le] at hcb
    linarith
  exact hct ▸ hc

/-- Jointly analytic dependence on all twelve coefficients, initial condition
and elapsed time along a given trajectory segment. The open time interval
contains the full closed segment, even for the perturbed fields. -/
theorem analytic_along (c : Coeff) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → Plane}
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z ((field c).eval (z t)) t) :
    ∃ f : Data × ℝ → Plane, ∃ U ∈ 𝓝 (c, z 0), ∃ δ > (0 : ℝ),
      (∀ t ∈ Icc 0 T, f ((c, z 0), t) = z t) ∧
      ∀ p ∈ U, f (p, 0) = p.2 ∧ ∀ t ∈ Ioo (-δ) (T + δ), AnalyticAt ℝ f (p, t) ∧
        HasDerivAt (fun s => f (p, s)) ((field p.1).eval (f (p, t))) t := by
  obtain ⟨f, U, hU, δ, hδ, hf⟩ := span_compact (d := (c, z 0)) hT rfl hz
  refine ⟨f, U, hU, δ, hδ, ?_, hf⟩
  have h := hf (c, z 0) (mem_of_mem_nhds hU)
  exact Field.segment_unique (f := fun t => f ((c, z 0), t))
    (fun t ht => (h.2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2) hz h.1

end
end FourCycles.Flow

namespace FourCycles

/-- Analytic dependence along a given finite trajectory of a fixed field. -/
theorem Field.analytic_flow (F : Field) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → Plane}
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t) :
    ∃ f : Plane × ℝ → Plane, ∃ U ∈ 𝓝 (z 0), ∃ δ > (0 : ℝ),
      (∀ t ∈ Icc 0 T, f (z 0, t) = z t) ∧
      ∀ x ∈ U, f (x, 0) = x ∧ ∀ t ∈ Ioo (-δ) (T + δ), AnalyticAt ℝ f (x, t) ∧
        HasDerivAt (fun s => f (x, s)) (F.eval (f (x, t))) t := by
  let c := Flow.coefficients F
  obtain ⟨g, V, hV, δ, hδ, heq, hg⟩ := Flow.analytic_along c hT hz
  have hmem : (fun x => (c, x)) ⁻¹' V ∈ 𝓝 (z 0) :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hV
  refine ⟨fun q => g ((c, q.1), q.2), _, hmem, δ, hδ, heq, ?_⟩
  intro x hx
  obtain ⟨hi, h⟩ := hg (c, x) hx
  refine ⟨hi, ?_⟩
  intro t ht
  obtain ⟨ha, hd⟩ := h t ht
  have ha' : AnalyticAt ℝ (fun q : Plane × ℝ => ((c, q.1), q.2)) (x, t) :=
    (show ContDiffAt ℝ ω _ (x, t) by fun_prop).analyticAt
  exact ⟨(ha.contDiffAt.comp (x, t) ha'.contDiffAt).analyticAt, hd⟩

end FourCycles
