module

public import Solution.SmallSpeed

/-! ### Lower bounds for the cubic throughout the projected upper passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Upper

open Track Chart

def r (d : Shot) := -d.pos⁻¹

theorem g_eq (p : Params) {s : ℝ} (hs : s ≠ 0) :
    Bottom.g p s = -s^3*G p (-s⁻¹) := by
  unfold Bottom.g G
  field_simp; ring

theorem eq_B (p : Params) (s : ℝ) : B p s = Bottom.g p s / f p s 0 := by simp [B,D]

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {d : ℕ → Shot}

theorem slope_limit (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Passage (p i) (C i) (b i) (d i)) :
    Tendsto (fun i => r (d i)) atTop (𝓝 1) := by
  simpa [r] using! ((pos_limit h hb hd).inv₀ (by norm_num)).neg

theorem small_deriv (h : Sequence p C 0) {η : ℝ} (he : 0 < η) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-2:ℝ) 1, |deriv (B (p i)) s| ≤ η := by
  let H := fun z : Pack => B (unpack z)
  have h₀ : H 0 = fun _ => 0 := by funext s; simp [H,eq_B,Bottom.g,unpack]
  apply eventually_compact isCompact_Icc
  intro s _
  have hc : ContDiffAt ℝ (0+1 : ℕ) (uncurry H) (0,s) := by
    unfold H B
    apply ContDiffAt.div
    · simp only [D,Bottom.g,unpack]; fun_prop
    · simp only [f,unpack]; fun_prop
    norm_num [f,unpack]
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 s
  have ht : Tendsto Prod.fst l atTop := tendsto_fst
  have hu : Tendsto Prod.snd l (𝓝 s) := tendsto_snd
  have hl := ((partial_smooth (n := 0) hc).continuousAt.tendsto.comp
    (((pack_limit h).comp ht).prodMk_nhds hu)).abs
  rw [uncurry_apply_pair,part,h₀,deriv_const',abs_zero] at hl
  exact (hl.eventually_lt_const he).mono fun _ hi => hi.le

structure Estimate (p : Params) (C : Orbit) (b : ℝ) (d : Shot) (N : ℕ) : Prop where
  location : d.pos ∈ Ioo (-2:ℝ) (-1/2)
  bounds : ∀ s ∈ Icc d.pos 1, f p s 0 ∈ Ioo (1/2:ℝ) 2 ∧ 0 < B p s ∧
    Real.exp (-T C b) ≤ (8*N*B p s)^N

theorem estimate (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Passage (p i) (C i) (b i) (d i)) {N : ℕ} (hn : 0 < N) :
    ∀ᶠ i in atTop, Estimate (p i) (C i) (b i) (d i) N := by
  have hs := pos_limit h hb hd
  filter_upwards [hd,f_bound h,hs.eventually_const_lt (by norm_num : (-2:ℝ) < -1),
    hs.eventually_lt_const (by norm_num : (-1:ℝ) < -1/2),
    small_deriv h (η := 1/(2*N)) (by positivity)] with i hi hf ha hc hg
  have ht := hi.transit
  have he : (d i).y (T (C i) (b i)) = 1 := ht.last.trans hi.arc.terminal
  have hl : (d i).y 0 < (d i).y (T (C i) (b i)) := he ▸ hc.trans (by norm_num)
  have hw : Icc ((d i).y 0) ((d i).y (T (C i) (b i))) ⊆ Icc (-2:ℝ) 1 :=
    Icc_subset_Icc ha.le he.le
  have hh : ContinuousOn (d i).y (Icc 0 (T (C i) (b i))) :=
    fun t hu => (ht.ode _ hu).continuousAt.continuousWithinAt
  refine ⟨⟨ha,hc⟩,?_⟩
  intro s hs
  rw [← he] at hs
  obtain ⟨t,hu,rfl⟩ := intermediate_value_Icc ht.time.le hh hs
  have hp := ht.covers hl t hu
  refine ⟨hf _ (hw hs),hp,?_⟩
  have hm := ht.exp_le hn (fun z hz => hg _ (hw (ht.range hl _ hz))) t hu
  rwa [abs_of_pos hp] at hm

end DH5.Upper
end
