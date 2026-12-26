module

public import FourCycles.FlowAlong
public import FourCycles.PositiveRay

@[expose] public section

/-!
# Analytic first returns on transverse sections

The existence of a transverse hit gives a nearby root by the implicit
function theorem. To show it is the first return, exclude all other hits
uniformly on the time interval, including the two ends.
-/

open Filter Set
open scoped Topology ContDiff

namespace FourCycles.Flow

noncomputable section

private theorem event {f : Data × ℝ → ℝ} {p : Data} {s : ℝ}
    (hf : AnalyticAt ℝ f (p, s)) (hd : deriv (fun t => f (p, t)) s ≠ 0) :
    ∃ τ : Data → ℝ, τ p = s ∧ AnalyticAt ℝ τ p ∧
      (∀ᶠ q in 𝓝 p, f (q, τ q) = f (p, s)) ∧
      (∀ᶠ a in 𝓝 (p, s), f a = f (p, s) ↔ τ a.1 = a.2) := by
  have hc := hf.contDiffAt (n := ω)
  have hh : HasDerivAt (fun t => f (p, t)) (fderiv ℝ f (p, s) (0, 1)) s :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
  rw [hh.deriv] at hd
  have hi : (fderiv ℝ f (p, s) ∘L .inr ℝ Data ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hc.implicitFunction hn hi, hc.implicitFunction_apply_self hn hi,
    (hc.contDiffAt_implicitFunction hn hi).analyticAt, hc.eventually_apply_implicitFunction hn hi,
    hc.eventually_apply_eq_iff_implicitFunction hn hi⟩

/-- Uniform exclusion of other intersections. Rescale time to `[0,1]`
so that the endpoint may vary with the data. -/
private theorem avoid_hits {S : Set Plane} {ψ : Data × ℝ → Plane} {τ : Data → ℝ} {p : Data}
    (hp : 0 < τ p) (ht : ContinuousAt τ p)
    (hd : ∀ t ∈ Icc 0 (τ p), ContinuousAt ψ (p, t))
    (hi : ∀ t ∈ Ioo 0 (τ p), ψ (p, t) ∉ closure S)
    (h₀ : ∀ᶠ q in 𝓝 (p, 0), q.1.2 ∈ S → ψ q ∈ S → q.2 = 0)
    (h₁ : ∀ᶠ q in 𝓝 (p, τ p), ψ q ∈ S → q.2 = τ q.1) :
    ∀ᶠ a in 𝓝 p, a.2 ∈ S → ∀ t ∈ Ioo 0 (τ a), ψ (a, t) ∉ S := by
  have hnear (t : ℝ) (ht' : t ∈ Icc 0 (τ p)) :
      ∀ᶠ q in 𝓝 (p, t), q.1.2 ∈ S → q.2 ∈ Ioo 0 (τ q.1) → ψ q ∉ S := by
    rcases ht'.1.eq_or_lt with rfl | hpos
    · exact h₀.mono fun _ h hs htq hmem => htq.1.ne' (h hs hmem)
    rcases ht'.2.lt_or_eq with hlt | rfl
    · have hnot := (hd t ht').preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds (hi t ⟨hpos, hlt⟩))
      filter_upwards [hnot] with q hq _ _ h
      exact hq (subset_closure h)
    · exact h₁.mono fun _ h _ htq hmem => htq.2.ne (h hmem)
  have hall : ∀ᶠ a in 𝓝 p, ∀ b ∈ Icc (0 : ℝ) 1, a.2 ∈ S → b * τ a ∈ Ioo 0 (τ a) →
      ψ (a, b * τ a) ∉ S := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have hbc : ContinuousAt (fun q : Data × ℝ => (q.1, q.2 * τ q.1)) (p, b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (ht.comp continuousAt_fst))
    exact hbc.tendsto.eventually (hnear (b * τ p)
      ⟨mul_nonneg hb.1 hp.le, mul_le_of_le_one_left hp.le hb.2⟩)
  filter_upwards [hall] with a ha hs t htime
  have hpos : 0 < τ a := htime.1.trans htime.2
  have hh := ha (t / τ a) ⟨div_nonneg htime.1.le hpos.le, (div_le_one hpos).mpr htime.2.le⟩ hs
  rw [div_mul_cancel₀ _ hpos.ne'] at hh
  exact hh htime

/-- Analytic flow with a local first-hit time. The initial data can vary in
both the quadratic coefficients and the initial point. -/
structure SectionFlow (c : Coeff) (z : ℝ → Plane) (T : ℝ) (S : Set Plane) where
  flow : Data × ℝ → Plane
  time : Data → ℝ
  δ : ℝ
  pos : 0 < δ
  agrees : ∀ t ∈ Icc 0 T, flow ((c, z 0), t) = z t
  regular : ∀ᶠ p in 𝓝 (c, z 0), flow (p, 0) = p.2 ∧
    ∀ t ∈ Ioo (-δ) (T + δ), AnalyticAt ℝ flow (p, t) ∧
      HasDerivAt (fun s => flow (p, s)) ((field p.1).eval (flow (p, t))) t
  time_eq : time (c, z 0) = T
  analytic_time : AnalyticAt ℝ time (c, z 0)
  analytic_end : AnalyticAt ℝ (fun p => flow (p, time p)) (c, z 0)
  first : ∀ᶠ p in 𝓝 (c, z 0), p.2 ∈ S → flow (p, time p) ∈ S ∧
    (field p.1).FirstHit S p.2 (flow (p, time p))

/-- Persistence of a transverse first return under perturbation. The level
equation describes the section locally at arrival and holds on the whole
section. The reference trajectory avoids the closure between events. -/
theorem analytic_section {c : Coeff} {z : ℝ → Plane} {T : ℝ} {S : Set Plane}
    {u : Plane → ℝ} (hT : 0 < T) (hz : ∀ t ∈ Icc 0 T, HasDerivAt z ((field c).eval (z t)) t)
    (hi : ∀ t ∈ Ioo 0 T, z t ∉ closure S) (hstart : z 0 ∈ S) (hstop : z T ∈ S)
    (hu : ∀ x ∈ S, u x = 0) (hu' : ∀ᶠ x in 𝓝 (z T), u x = 0 → x ∈ S)
    (ha : AnalyticAt ℝ u (z 0)) (hb : AnalyticAt ℝ u (z T))
    (hna : fderiv ℝ u (z 0) ((field c).eval (z 0)) ≠ 0)
    (hnb : fderiv ℝ u (z T) ((field c).eval (z T)) ≠ 0) :
    Nonempty (SectionFlow c z T S) := by
  obtain ⟨ψ, U, hU, δ, hδ, heq, hψ⟩ := analytic_along c hT.le hz
  let p := (c, z 0)
  let f := u ∘ ψ
  have hinit : ∀ᶠ q in 𝓝 p, ψ (q, 0) = q.2 := by
    filter_upwards [hU] with q hq using (hψ q hq).1
  have hreg (t : ℝ) (ht : t ∈ Icc 0 T) :=
    (hψ p (mem_of_mem_nhds hU)).2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hroot (t : ℝ) (ht : t ∈ Icc 0 T) (hm : z t ∈ S) (ha : AnalyticAt ℝ u (z t))
      (hn : fderiv ℝ u (z t) ((field c).eval (z t)) ≠ 0) :
      ∃ τ : Data → ℝ, τ p = t ∧ AnalyticAt ℝ τ p ∧
        (∀ᶠ q in 𝓝 p, f (q, τ q) = 0) ∧ (∀ᶠ a in 𝓝 (p, t), f a = 0 ↔ τ a.1 = a.2) := by
    have he : ψ (p, t) = z t := heq t ht
    rw [← he] at ha hn hm
    have hder : HasDerivAt (fun s => f (p, s))
        (fderiv ℝ u (ψ (p, t)) ((field c).eval (ψ (p, t)))) t :=
      ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hreg t ht).2
    have hevent := event (ha.comp (hreg t ht).1) (hder.deriv.symm ▸ hn)
    simpa only [Function.comp_apply, hu _ hm, f] using hevent
  obtain ⟨a, _, _, _, hau⟩ := hroot 0 ⟨le_rfl, hT.le⟩ hstart ha hna
  obtain ⟨τ, ht, ht', hτ, hτu⟩ := hroot T ⟨hT.le, le_rfl⟩ hstop hb hnb
  have h₀ : ∀ᶠ q in 𝓝 (p, 0), q.1.2 ∈ S → ψ q ∈ S → q.2 = 0 := by
    have hc : ContinuousAt (fun q : Data × ℝ => (q.1, (0 : ℝ))) (p, 0) := by fun_prop
    filter_upwards [hau, hc.tendsto.eventually hau, continuousAt_fst.tendsto.eventually hinit]
      with q hq hq' hstart hs hh
    exact (hq.mp (hu _ hh)).symm.trans (hq'.mp (hu _ (hstart.symm ▸ hs)))
  have h₁ : ∀ᶠ q in 𝓝 (p, τ p), ψ q ∈ S → q.2 = τ q.1 := by
    rw [ht]
    exact hτu.mono fun _ h hm => (h.mp (hu _ hm)).symm
  have hav := avoid_hits (ht.symm ▸ hT) ht'.continuousAt
    (fun t h => (hreg t (ht ▸ h)).1.continuousAt)
    (fun t h => (heq t (Ioo_subset_Icc_self (ht ▸ h))).symm ▸ hi t (ht ▸ h)) h₀ h₁
  have hend : AnalyticAt ℝ (fun q => ψ (q, τ q)) p := by
    have hh : AnalyticAt ℝ ψ (p, τ p) := ht.symm ▸ (hreg T ⟨hT.le, le_rfl⟩).1
    exact (hh.contDiffAt.comp p (contDiffAt_id.prodMk ht'.contDiffAt)).analyticAt
  have hend' : ψ (p, τ p) = z T := by rw [ht]; exact heq T ⟨hT.le, le_rfl⟩
  have htime : ∀ᶠ q in 𝓝 p, τ q ∈ Ioo 0 (T + δ) := ht'.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds (show τ p ∈ Ioo 0 (T + δ) by rw [ht]; exact ⟨hT, lt_add_of_pos_right _ hδ⟩))
  refine ⟨⟨ψ, τ, δ, hδ, heq, ?_, ht, ht', hend, ?_⟩⟩
  · filter_upwards [hU] with q hq using hψ q hq
  · rw [← hend'] at hu'
    filter_upwards [hU, hav, htime, hτ, hend.continuousAt.tendsto.eventually hu']
      with q hq hav' hq' hqτ hmem hs
    refine ⟨hmem hqτ, τ q, hq'.1, fun t => ψ (q, t), (hψ q hq).1, rfl, ?_, hav' hs⟩
    intro t h
    exact ((hψ q hq).2 t ⟨by linarith [h.1], h.2.trans_lt hq'.2⟩).2

end
end FourCycles.Flow

namespace FourCycles.Rotation

/-- A transverse first hit of the ray persists analytically in the field
coefficients. The origin is an equilibrium of the reference field only. -/
theorem ray_section_flow {F : Field} {r s T : ℝ} {z : ℝ → Plane}
    (hT : 0 < T) (hr : 0 < r) (hs : 0 < s) (heq : F.eval 0 = 0)
    (h₀ : z 0 = (r, 0)) (h₁ : z T = (s, 0))
    (hz : ∀ t ∈ Icc 0 T, HasDerivAt z (F.eval (z t)) t)
    (hi : ∀ t ∈ Ioo 0 T, z t ∉ ray)
    (hna : (F.eval (r, 0)).2 ≠ 0) (hnb : (F.eval (s, 0)).2 ≠ 0) :
    Nonempty (Flow.SectionFlow (Flow.coefficients F) z T ray) := by
  have hcl : closure ray ⊆ closedRay :=
    closure_minimal (fun _ h => ⟨h.1.le, h.2⟩) isClosed_closedRay
  have hn (t : ℝ) (ht : t ∈ Ioo 0 T) : z t ∉ closure ray := by
    intro h
    apply hi t ht
    apply mem_ray (hcl h)
    intro hzero
    have hst (a : ℝ) (_ : a ∈ Icc 0 t) : HasDerivAt (fun _ : ℝ => (0 : Plane)) (F.eval 0) a :=
      heq.symm ▸ hasDerivAt_const a 0
    have hh := Field.segment_unique_left (F := F) (f := z) (g := fun _ => 0)
      (fun a ha => hz a ⟨ha.1, ha.2.trans ht.2.le⟩) hst hzero (left_mem_Icc.mpr ht.1.le)
    exact hr.ne' (congrArg Prod.fst (h₀.symm.trans hh))
  refine Flow.analytic_section (u := Prod.snd) hT hz hn ?_ ?_ (fun _ h => h.2) ?_
    analyticAt_snd analyticAt_snd ?_ ?_
  · rw [h₀]; exact ⟨hr, rfl⟩
  · rw [h₁]; exact ⟨hs, rfl⟩
  · rw [h₁]
    filter_upwards [continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds hs)] with x hx hx'
    exact ⟨hx, hx'⟩
  · rw [fderiv_snd, h₀]; exact hna
  · rw [fderiv_snd, h₁]; exact hnb

/-- A return to the positive ray on a compact invariant interval is continuous
including the endpoints and real analytic in the interior. -/
theorem analytic_hit {F : Field} {l h : ℝ} (hl : 0 < l) (h0 : F.eval 0 = 0)
    {f : ℝ → ℝ} (hm : MapsTo f (Icc l h) (Icc l h))
    (ht : ∀ r ∈ Icc l h, F.FirstHit ray (r, 0) (f r, 0))
    (hn : ∀ r ∈ Icc l h, (F.eval (r, 0)).2 ≠ 0) :
    ContinuousOn f (Icc l h) ∧ AnalyticOnNhd ℝ f (Ioo l h) := by
  have hlocal (r : ℝ) (hr : r ∈ Icc l h) :
      ∃ g : ℝ → ℝ, AnalyticAt ℝ g r ∧ ∀ᶠ t in 𝓝 r, t ∈ Icc l h → f t = g t := by
    obtain ⟨T, hT, z, h₀, h₁, hz, hi⟩ := ht r hr
    obtain ⟨H⟩ := ray_section_flow hT (hl.trans_le hr.1) (hl.trans_le (hm hr).1) h0
      h₀ h₁ hz hi (hn r hr) (hn (f r) (hm hr))
    let d : ℝ → Flow.Data := fun t => (Flow.coefficients F, (t, 0))
    have hrd : (Flow.coefficients F, z 0) = d r := by rw [h₀]
    have hd : ContDiffAt ℝ ω d r := by unfold d; fun_prop
    let q := fun t => H.flow (d t, H.time (d t))
    have hc := H.analytic_end
    have hh := H.first
    rw [hrd] at hc hh
    refine ⟨fun t => (q t).1, (hc.contDiffAt.comp r hd).fst.analyticAt, ?_⟩
    filter_upwards [hd.continuousAt.tendsto.eventually hh] with t hhit htm
    obtain ⟨hq, hq'⟩ := hhit ⟨hl.trans_le htm.1, rfl⟩
    exact congrArg Prod.fst ((ht t htm).unique hq' ⟨hl.trans_le (hm htm).1, rfl⟩ hq)
  constructor
  · intro r hr
    obtain ⟨g, hg, hh⟩ := hlocal r hr
    exact hg.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr hh) (hh.self_of_nhds hr)
  · intro r hr
    obtain ⟨g, hg, hh⟩ := hlocal r (Ioo_subset_Icc_self hr)
    apply hg.congr
    filter_upwards [hh, isOpen_Ioo.mem_nhds hr] with t h ht
    exact (h (Ioo_subset_Icc_self ht)).symm

end FourCycles.Rotation
