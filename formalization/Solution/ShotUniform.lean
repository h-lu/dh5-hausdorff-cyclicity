module

public import Solution.ShotEstimates

/-! ### Neighborhoods for uniform estimates with fixed exterior constants -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {p : E}
    {K : Set F} {P : ℝ → E → F → Prop}

theorem uniform_bound (hk : IsCompact K)
    (h : ∀ x ∈ K, ∀ᶠ w in (atTop : Filter ℝ) ×ˢ 𝓝 (p,x), P w.1 w.2.1 w.2.2) :
    ∃ M : ℝ, 1 < M ∧ ∀ᶠ q in 𝓝 p, ∀ x ∈ K, P M q x := by
  have he : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 p, ∀ x ∈ K, P z.1 z.2 x := by
    apply eventually_compact hk
    intro x hx
    have ht : Tendsto (fun z : (ℝ × E) × F => (z.1.1,z.1.2,z.2))
        ((atTop ×ˢ 𝓝 p) ×ˢ 𝓝 x) (atTop ×ˢ 𝓝 (p,x)) :=
      (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
    exact ht.eventually (h _ hx)
  obtain ⟨_,ha,_,hb,hh⟩ := eventually_prod_iff.mp he
  obtain ⟨M,hM,hm⟩ := (ha.and (eventually_gt_atTop 1)).exists
  exact ⟨M,hm,hb.mono fun _ hi => hh hM hi⟩

theorem large_of_cont {f : E → ℝ} (h : ContinuousAt f p) :
    ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 p, |f z.2| ≤ z.1 := by
  exact ((eventually_ge_atTop (|f p|+1)).prod_mk
    (h.abs.eventually_lt_const (lt_add_one _))).mono fun _ hi => hi.2.le.trans hi.1

theorem large_pull {ι : Type} {l : Filter ι} {k : ι → ℝ} {u : ι → E}
    (hk : Tendsto k l atTop) (hu : Tendsto u l (𝓝 p))
    {P : ℝ × E → Prop} (hp : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 p, P z) :
    ∀ᶠ i in l, P (k i,u i) := (hk.prodMk hu).eventually hp

theorem shrink {R : ℝ × E → Prop} {Q : E → Prop}
    (hh : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 p, R z) (hq : ∀ᶠ z in 𝓝 p, Q z) :
    ∃ M, 1 < M ∧ ∀ᶠ z in 𝓝 p, R (M,z) ∧ Q z := by
  obtain ⟨_,ha,_,hb,hh⟩ := eventually_prod_iff.mp hh
  obtain ⟨M,hM,hm⟩ := (ha.and (eventually_gt_atTop 1)).exists
  exact ⟨M,hm,(hb.mono fun _ hi => hh hM hi).and hq⟩

def center : Param := (1,0,0)

def Close (δ : ℝ) (q : Param) := |q.1-1| ≤ δ ∧ |q.2.1| ≤ δ ∧ |q.2.2| ≤ δ

theorem Close.mono {δ δ' : ℝ} {q : Param} (h : Close δ q) (hh : δ ≤ δ') :
    Close δ' q := ⟨h.1.trans hh,h.2.1.trans hh,h.2.2.trans hh⟩

theorem close_dist {δ : ℝ} {q : Param} : Close δ q ↔ dist q center ≤ δ := by
  simp [Close,center,Prod.dist_eq,Real.dist_eq,max_le_iff]

theorem close_radius {P : Param → Prop} (h : ∀ᶠ q in 𝓝 center, P q) :
    ∃ δ > 0, ∀ q, Close δ q → P q := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r/2,half_pos hr,fun _ hi => hh ((close_dist.mp hi).trans_lt (half_lt_self hr))⟩

theorem close_joint {P : Param → ℝ → Prop} {s : ℝ}
    (h : ∀ᶠ q in 𝓝 (center,s), P q.1 q.2) :
    ∃ δ > 0, ∀ q, Close δ q → ∀ t, |t-s| ≤ δ → P q t := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r/2,half_pos hr,fun q hi t ht => hh (y := (q,t)) ?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨(close_dist.mp hi).trans_lt (half_lt_self hr),by simpa [Real.dist_eq] using ht.trans_lt (half_lt_self hr)⟩

end DH5.Three
end
