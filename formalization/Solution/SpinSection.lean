module

public import Solution.SpinEndpoint

/-! ### A fixed radial section for the signed family -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

structure SpinSection (X : QuadField) (m p : Point) (σ β : ℝ) (C : Orbit)
    (P τ : ℝ → ℝ → ℝ) (r T : ℝ) : Prop where
  ret : IsFirstReturnMap (spin X σ β) C p (p-m) T (P β) (τ β) r
  map : ContDiffAt ℝ 2 (uncurry P) (β,0)
  time : ContDiffAt ℝ 2 (uncurry τ) (β,0)
  hit : ∀ᶠ z : Point in 𝓝 (β,0), firstHit (spin X σ z.1) m p r z.2 (P z.1 z.2) (τ z.1 z.2)
  dec : deriv (fun t => disp (P t) 0) β < 0

variable {X : QuadField} {m p : Point} {σ β : ℝ} {C : Orbit}
theorem turns.transverse (ht : turns X m σ p) : det2 (X.eval p) (p-m) ≠ 0 := by
  rw [show det2 (X.eval p) (p-m) = -det2 (p-m) (X.eval p) by unfold det2; ring]
  exact neg_ne_zero.mpr (right_ne_zero_of_mul ht.ne')

theorem oriented.section (hs : sense σ) (ho : oriented (spin X σ β) m σ C) (hp : p ∈ C) :
    ∃ P τ r T, SpinSection X m p σ β C P τ r T := by
  obtain ⟨γ,T,h₀,hγ⟩ := exists_isMinimalPeriodParam ho.1.1 p hp
  have htr := (ho.2 _ hp).transverse
  obtain ⟨d,r,F,G,hd,hr,hf,hg,hF,hG,hh⟩ := exists_parametric_firstReturnMap h₀ hγ htr
  let P := fun t s => F (spin X σ t,s)
  let τ := fun t s => G (spin X σ t,s)
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (spin X σ β,s)) := by fun_prop
  have he : IsFirstReturnMap (spin X σ β) C p (p-m) T (P β) (τ β) r :=
    ⟨hp,⟨γ,h₀,hγ⟩,htr,hr,hf.comp hc.contDiffOn (fun _ h => ⟨Metric.mem_ball_self hd,h⟩),
      hg.comp hc.contDiffOn (fun _ h => ⟨Metric.mem_ball_self hd,h⟩),hF,hG,
      hh _ (Metric.mem_ball_self hd)⟩
  let J := fun z : Point => (spin X σ z.1,z.2)
  have hj : ContDiffAt ℝ 2 J (β,0) :=
    ((spin_smooth X σ β).comp (f := Prod.fst) (β,(0:ℝ)) contDiffAt_fst).prodMk contDiffAt_snd
  have hu : Metric.ball (spin X σ β) d ×ˢ Ioo (-r) r ∈ 𝓝 (J (β,0)) :=
    (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨Metric.mem_ball_self hd,neg_lt_zero.mpr hr,hr⟩
  have h2 := WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)
  have hP : ContDiffAt ℝ 2 (uncurry P) (β,0) := ((hf.contDiffAt hu).of_le h2).comp _ hj
  have hτ : ContDiffAt ℝ 2 (uncurry τ) (β,0) := ((hg.contDiffAt hu).of_le h2).comp _ hj
  have hh' : ∀ᶠ z : Point in 𝓝 (β,0), firstHit (spin X σ z.1) m p r z.2
      (P z.1 z.2) (τ z.1 z.2) := by
    have hv : uncurry P (β,0) ∈ Ioo (-r) r := by
      change F _ ∈ _
      rw [hF]; exact ⟨neg_lt_zero.mpr hr,hr⟩
    filter_upwards [hj.continuousAt hu,hP.continuousAt (isOpen_Ioo.mem_nhds hv)] with z hz hw
    obtain ⟨u,hd,h₀',h₁,ht,hn⟩ := hh _ hz.1 _ hz.2
    exact ⟨hz.2,hw,ht,u,hd,h₀',h₁,hn⟩
  refine ⟨P,τ,r,T,he,hP,hτ,hh',?_⟩
  have hk : ContDiffAt ℝ 2 (fun s : ℝ => (s,(0:ℝ))) β := by fun_prop
  simp only [disp,sub_zero]
  refine spin_endpoint (P := fun z => P z 0) (τ := fun z => τ z 0) hs ho hp he.2.1 (hP.comp (f := fun s => (s,(0:ℝ))) β hk) (hτ.comp (f := fun s => (s,(0:ℝ))) β hk) hG ?_
  filter_upwards [hk.continuousAt.eventually hh'] with s hs'
  obtain ⟨_,_,ht,u,hd',hz',hw',_⟩ := hs'
  exact ⟨ht,u,hd',by simpa [sectionPoint] using hz',hw'⟩

end DH5
end
