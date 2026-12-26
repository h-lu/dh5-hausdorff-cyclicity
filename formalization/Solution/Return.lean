module

public import Solution.Travel

/-! ### Bounded travel on a line section gives jets of positive iterates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def Return (X : QuadField) (C : Orbit) (p n : Point) (f : ℝ → ℝ) :=
  ∃ T τ r, IsFirstReturnMap X C p n T f τ r

variable {X : QuadField} {C : Orbit} {p n : Point} {f g : ℝ → ℝ} {T r : ℝ} {τ : ℝ → ℝ}

theorem line_inj (p : Point) (hn : n ≠ 0) : Injective (line p n) := by
  intro a b hab
  have he : (a-b) • n = 0 := by rw [sub_smul,sub_eq_zero]; exact add_left_cancel hab
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hn)

theorem first_split (h : IsFirstReturnMap X C p n T f τ r)
    {s u t : ℝ} (hs : s ∈ Ioo (-r) r) (hu : u ∈ Ioo (-r) r)
    (ht : Travel X (line p n s) (line p n u) t) :
    u = f s ∨ Travel X (line p n (f s)) (line p n u) (t-τ s) := by
  obtain ⟨γ,hγ,h₀,h₁,hpos,he⟩ := h.2.2.2.2.2.2.2.2 s hs
  have hv : Travel X (line p n s) (line p n (f s)) (τ s) := ⟨hpos,γ,hγ,h₀,h₁⟩
  rcases lt_trichotomy t (τ s) with hl|heq|hr
  · obtain ⟨ht,u',hd,hu₀,hu₁⟩ := ht
    have hk := hd.unique (show DRR.Segment X γ (τ s) from hγ) (hu₀.trans h₀.symm)
      (right_mem_Icc.mpr ht.le) ⟨ht.le,hl.le⟩
    exact (he t ⟨ht,hl⟩ ⟨u,hu,hu₁.symm.trans hk⟩).elim
  · subst t
    have hn : n ≠ 0 := by
      intro he'
      exact h.2.2.1 (by rw [he']; simp [det2])
    exact Or.inl (line_inj p hn (ht.unique hv))
  exact Or.inr (ht.tail hv hr)

namespace Return
variable (h : Return X C p n f)
include h

theorem smooth : C2 f 0 := by
  obtain ⟨_,_,_,h⟩ := h
  have hr := h.2.2.2.1
  exact (h.2.2.2.2.1.contDiffAt (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)).of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))

theorem fixed : f 0 = 0 := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1

theorem first : deriv f 0 = floquetMultiplier X C :=
  (floquetMultiplier_eq_deriv h.choose_spec.choose_spec.choose_spec).symm

theorem route : Route X (line p n) (line p n) 0 f := by
  refine ⟨h.smooth,?_⟩
  obtain ⟨T,τ,r,h⟩ := h
  have hr := h.2.2.2.1
  have hm := Ioo_mem_nhds (neg_lt_zero.mpr hr) hr
  have hc := h.2.2.2.2.2.1.continuousOn.continuousAt hm
  refine ⟨τ 0+1,?_⟩
  filter_upwards [hm,hc.tendsto.eventually_lt_const (lt_add_one _)] with s hs hb
  obtain ⟨γ,hγ,h₀,h₁,hpos,_⟩ := h.2.2.2.2.2.2.2.2 s hs
  exact ⟨τ s,hb.le,hpos,γ,hγ,h₀,h₁⟩

theorem iterates (K : ℝ) :
    ∃ N : ℕ, ∀ᶠ z : Point in 𝓝 (0,0),
      Via X (line p n z.1) (line p n z.2) K → ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ z.2 = f^[k] z.1 := by
  have hf := h.smooth
  have he := h.fixed
  obtain ⟨T,τ,r,h⟩ := h
  have hr := h.2.2.2.1
  have hm := Ioo_mem_nhds (neg_lt_zero.mpr hr) hr
  have hc := h.2.2.2.2.2.1.continuousOn.continuousAt hm
  have hp : 0 < τ 0 := by
    rw [h.2.2.2.2.2.2.2.1]
    exact h.2.1.choose_spec.2.1
  suffices ∀ N : ℕ, ∀ᶠ z : Point in 𝓝 (0,0),
      Via X (line p n z.1) (line p n z.2) (N*(τ 0/2)) →
        ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ z.2 = f^[k] z.1 by
    obtain ⟨N,hN⟩ := exists_nat_gt (K/(τ 0/2))
    rw [div_lt_iff₀ (by positivity)] at hN
    refine ⟨N,(this N).mono fun z hz hq => ?_⟩
    obtain ⟨t,ht,hw⟩ := hq
    exact hz ⟨t,ht.trans hN.le,hw⟩
  intro N
  induction N with
  | zero =>
    filter_upwards with z hz
    obtain ⟨t,ht,hw⟩ := hz
    simp only [Nat.cast_zero,zero_mul] at ht
    exact (hw.1.not_ge ht).elim
  | succ N ih =>
    have hg : Tendsto (fun z : Point => (f z.1,z.2)) (𝓝 (0,0)) (𝓝 (0,0)) :=
      (show Tendsto f (𝓝 0) (𝓝 0) by simpa only [he] using hf.continuousAt.tendsto).comp
        continuousAt_fst.tendsto |>.prodMk_nhds continuousAt_snd.tendsto
    have hL : Tendsto (@Prod.fst ℝ ℝ) (𝓝 (0,0)) (𝓝 0) := continuousAt_fst
    have hR : Tendsto (@Prod.snd ℝ ℝ) (𝓝 (0,0)) (𝓝 0) := continuousAt_snd
    have hs : ∀ᶠ z : Point in 𝓝 (0,0), z.1 ∈ Ioo (-r) r ∧ z.2 ∈ Ioo (-r) r ∧ τ 0/2 < τ z.1 :=
      (hL.eventually (eventually_mem_set.mpr hm)).and ((hR.eventually (eventually_mem_set.mpr hm)).and
        (hL.eventually (hc.tendsto.eventually_const_lt (half_lt_self hp))))
    filter_upwards [hg.eventually ih,hs] with z hz hw hq
    obtain ⟨t,ht,ht'⟩ := hq
    rcases first_split h hw.1 hw.2.1 ht' with h₁|h₂
    · exact ⟨1,by decide,Nat.succ_pos _,h₁⟩
    have hb : t - τ z.1 ≤ N*(τ 0/2) := by
      rw [Nat.cast_succ] at ht
      linarith only [ht,hw.2.2]
    obtain ⟨k,hk,hk',heq⟩ := hz ⟨_,hb,h₂⟩
    exact ⟨k+1,Nat.succ_pos _,Nat.succ_le_succ hk',heq⟩

theorem jets (hg : Route X (line p n) (line p n) 0 g) (he : g 0 = 0) :
    ∃ k : ℕ, 0 < k ∧ deriv g 0 = (floquetMultiplier X C)^k ∧
      (floquetMultiplier X C = 1 → dd g 0 = (k:ℝ)*dd f 0) := by
  obtain ⟨hc,K,hK⟩ := hg
  obtain ⟨N,hN⟩ := h.iterates K
  have ht : Tendsto (fun s => (s,g s)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds (by simpa only [he] using hc.continuousAt.tendsto)
  rw [← h.first]
  exact jets_of_iterates h.smooth hc h.fixed he
    ((hK.and (ht.eventually hN)).mono fun _ hi => hi.2 hi.1)

end Return
end DH5
end
