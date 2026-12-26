module

public import Solution.Graphic
public import Solution.Mark

/-! ### The forward Hausdorff estimate on all marked orbits -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

/-- A filter that allows an arbitrary witness above each parameter. -/
def choices {α β : Type*} (l : Filter α) (P : α → β → Prop) : Filter (α × β) :=
  comap Prod.fst l ⊓ 𝓟 {q | P q.1 q.2}

theorem choices_fst {α β : Type*} {l : Filter α} {P : α → β → Prop} :
    Tendsto Prod.fst (choices l P) l := tendsto_comap.mono_left inf_le_left

theorem choices_prop {α β : Type*} {l : Filter α} {P : α → β → Prop} :
    ∀ᶠ q in choices l P, P q.1 q.2 := by
  rw [choices,eventually_inf_principal]
  exact Eventually.of_forall fun _ h => h

theorem choices_iff {α β : Type*} {l : Filter α} {P : α → β → Prop} {Q : α × β → Prop} :
    (∀ᶠ q in choices l P, Q q) ↔ ∀ᶠ a in l, ∀ b, P a b → Q (a,b) := by
  rw [choices,eventually_inf_principal,eventually_comap]
  apply eventually_congr
  filter_upwards with a
  exact ⟨fun h b => h (a,b) rfl,by rintro h ⟨x,y⟩ rfl; exact h y⟩

theorem eventually_compact {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {K : Set β} (hK : IsCompact K) {P : α → β → Prop}
    (h : ∀ b ∈ K, ∀ᶠ q : α × β in l ×ˢ 𝓝 b, P q.1 q.2) :
    ∀ᶠ a in l, ∀ b ∈ K, P a b := by
  have hh : {q : α × β | P q.1 q.2} ∈ l ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall h
  obtain ⟨u,hu,v,hv,he⟩ := mem_prod_iff.mp hh
  exact mem_of_superset hu fun a ha b hb => he (show (a,b) ∈ u ×ˢ v from
    ⟨ha,subset_of_mem_nhdsSet hv hb⟩)

theorem gauge_limit {α : Type*} {l : Filter α} {Y : α → QuadField}
    {m v : α → Point} {C : α → Orbit} {w : Point}
    (hy : Tendsto Y l (𝓝 base)) (hm : Tendsto m l (𝓝 m₀)) (hv : Tendsto v l (𝓝 w))
    (h : ∀ᶠ t in l, marked (Y t) (m t) (C t) ∧ (Y t).eval (m t) = 0) :
    Tendsto (fun t => rad (C t) (m t) (v t)) l (𝓝 (Gauge.limit w)) := by
  have hl : Continuous Gauge.limit := by unfold Gauge.limit; fun_prop
  have hw : Continuous Gauge.weight := by unfold Gauge.weight; fun_prop
  have he := (Gauge.tends hy hm h).mul ((hw.tendsto _).comp hv)
  rw [zero_mul] at he
  have ha := (hl.tendsto _).comp hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using ha.sub he)
    (by simpa only [add_zero] using ha.add he)
  · filter_upwards [h] with t ht
    exact sub_le_iff_le_add'.mpr (by
      have hh := (abs_le.mp (Gauge.approx ht.1 ht.2 (v t))).1
      dsimp only [Function.comp_def]
      linarith only [hh])
  · filter_upwards [h] with t ht
    exact sub_le_iff_le_add'.mp (abs_le.mp (Gauge.approx ht.1 ht.2 (v t))).2

theorem orbit_limit {α : Type*} {l : Filter α} {Y : α → QuadField}
    {m : α → Point} {C : α → Orbit} {u : α → Circle} {z : Circle}
    (hy : Tendsto Y l (𝓝 base)) (hm : Tendsto m l (𝓝 m₀)) (hu : Tendsto u l (𝓝 z))
    (h : ∀ᶠ t in l, marked (Y t) (m t) (C t) ∧ (Y t).eval (m t) = 0) :
    Tendsto (fun t => orbitMap (C t) (m t) (u t)) l (𝓝 (graphicMap z)) := by
  have hv := (dir_cont.tendsto z).comp hu
  have hh := hm.prodMk_nhds (hv.prodMk_nhds (gauge_limit hy hm hv h))
  have hl := (lift_cont.tendsto _).comp hh
  simp only [Function.comp_def,graphic_lift] at hl
  have he := (unit_cont (q := graphicMap z) (by rw [graphic_norm]; norm_num)).tendsto.comp hl
  rw [unit_of_norm (graphic_norm z)] at he
  exact he

theorem gap_tendsto {α : Type*} {l : Filter α} {Y : α → QuadField}
    {m : α → Point} {C : α → Orbit}
    (hy : Tendsto Y l (𝓝 base)) (hm : Tendsto m l (𝓝 m₀))
    (h : ∀ᶠ t in l, marked (Y t) (m t) (C t) ∧ (Y t).eval (m t) = 0) :
    Tendsto (fun t => gap (C t)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ t in l, ∀ z ∈ (univ : Set Circle),
      dist (orbitMap (C t) (m t) z) (graphicMap z) < ε/2 := by
    apply eventually_compact isCompact_univ
    intro z _
    have hf : Tendsto Prod.fst (l ×ˢ 𝓝 z) l := tendsto_fst
    have hs : Tendsto Prod.snd (l ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hu := orbit_limit (hy.comp hf) (hm.comp hf) hs (C := C ∘ Prod.fst) (hf.eventually h)
    exact (hu.dist ((graphic_cont.tendsto _).comp hs)).eventually
      (gt_mem_nhds (by rw [dist_self]; exact half_pos hε))
  filter_upwards [h,hh] with t ht hu
  rw [Real.dist_eq,sub_zero, gap,abs_of_nonneg Metric.hausdorffDist_nonneg,
    ← orbit_range ht.1, ← graphic_range]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_)
    (half_lt_self hε)
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,mem_range_self z,(hu z trivial).le⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,mem_range_self z,by rw [dist_comm]; exact (hu z trivial).le⟩

theorem uniform_gap (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ X in 𝓝 base, ∃ m, source X m ∧ ∀ C, marked X m C → gap C < ρ := by
  obtain ⟨M,hM,ha,hs⟩ := source_continuation
  let l := choices (𝓝 base) (fun X => marked X (M X))
  have hf : Tendsto Prod.fst l (𝓝 base) := choices_fst
  have hm : Tendsto (M ∘ Prod.fst) l (𝓝 m₀) := hM ▸ ha.continuousAt.tendsto.comp hf
  have hg : Tendsto (fun q : QuadField × Orbit => gap q.2) l (𝓝 0) := by
    apply gap_tendsto hf hm
    filter_upwards [hf.eventually hs,show ∀ᶠ q in l, marked q.1 (M q.1) q.2 from choices_prop]
      with q h₁ h₂
    exact ⟨h₂,h₁.1.1⟩
  have hu : ∀ᶠ q in l, gap q.2 < ρ := hg.eventually (gt_mem_nhds hρ)
  unfold l at hu
  rw [choices_iff] at hu
  filter_upwards [hs,hu] with X h₁ h₂
  exact ⟨M X,h₁,h₂⟩

end DH5
end
