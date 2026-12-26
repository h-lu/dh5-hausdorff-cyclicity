module

public import Solution.ExampleAxes

/-! ### Two periodic images suffice at each point of the closed angle band -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

variable {X : QuadField} {m : Point} {a b τ k R f g η η₀ ρ : ℝ}

def Two (X : QuadField) : Prop := ∃ C D, C ≠ D ∧ marked X m₀ C ∧ marked X m₀ D

theorem Two.pair (h : Two X) (hc : configuration X m₀) (hg : ∀ C, marked X m₀ C → gap C < ρ) :
    closePair X m₀ ρ := by
  obtain ⟨C,D,hn,hc',hd⟩ := h
  rcases hc with (he|⟨F,hh,_⟩)|⟨F,hh,_⟩|⟨U,V,hu⟩
  · exact (he _ hc').elim
  · exact (hn (((hh _).mp hc').trans ((hh _).mp hd).symm)).elim
  · exact (hn (((hh _).mp hc').trans ((hh _).mp hd).symm)).elim
  exact ⟨U,V,hu,hg U ((hu.2.1 _).mpr (.inl rfl)),hg V ((hu.2.1 _).mpr (.inr rfl))⟩

theorem Two.coexist (h : Two (rotate X f)) (hs : commonSense (rotate X f) m₀ 1)
    (hf : |f| < R) : f ∈ coexistence R X m₀ 1 := by
  obtain ⟨C,D,hn,hc,hd⟩ := h
  refine ⟨abs_lt.mp hf,C,D,hn,?_⟩
  rw [one_mul]
  exact ⟨hs.2 C hc,hs.2 D hd⟩

theorem fold_near (hη : 0 < η) (hρ : 0 < ρ) :
    ∀ᶠ X in 𝓝 base, localZero X m₀ → ∀ R f g, diagram R X m₀ 1 f g →
      near (rotate X f) η ∧ source (rotate X f) m₀ ∧
        ∃ C, doubleCycle (rotate X f) C ∧ inside C m₀ ∧ gap C < ρ := by
  obtain ⟨δ,hδ,hh⟩ := rotation_nbhd ((nearby_marked hρ).and
    (eventually_mem_set.mpr (Metric.ball_mem_nhds base hη)))
  filter_upwards [IntervalAt.small δ hδ,Metric.ball_mem_nhds base hδ] with X hw hx hm R f g hd
  obtain ⟨u,v,hu,he⟩ := hd.window
  have hf : |f| < δ := by
    rw [abs_of_nonpos hd.2.1.2.1]
    linarith only [hw m₀ hm u v hu,he,hd.2.1.2.2.1]
  obtain ⟨hh',hk⟩ := hh X (by rwa [Metric.mem_ball,dist_eq_norm] at hx) f hf
  obtain ⟨hs,_,hg⟩ := hh' m₀ (hm.rotate f)
  obtain ⟨_,_,_,C,_,_,_,_,hc,hc',_⟩ := hd
  have hC : marked (rotate X f) m₀ C := by simpa using ((hc C).mpr rfl).1
  rw [Metric.mem_ball,dist_eq_norm] at hk
  exact ⟨⟨not_base (hm.rotate f) hC,hk⟩,hs,C,by simpa using hc',hC.2,hg C hC⟩

def Band (k : ℝ) (Y : ℝ → QuadField) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ Real.exp (-k/ε) → Two (rotate (Y ε) β)

theorem bands (hr : 0 < R) (hη₀ : 0 < η₀) (hl : rotationLaw R η₀)
    (hk : 0 < k) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 1))
    (hb : Band k (fun ε => exampleField a b τ (c ε) ε)) (hη : 0 < η) (hρ : 0 < ρ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), exampleBand R k ε η ρ (exampleField a b τ (c ε) ε) := by
  let Y := fun ε => exampleField a b τ (c ε) ε
  have ht : Tendsto Y (𝓝[>] 0) (𝓝 base) := limit hc a b τ
  obtain ⟨δ,hδ,hp⟩ := rotation_nbhd (nearby_marked hρ)
  have hd := flat hk 0
  simp only [pow_zero,div_one] at hd
  filter_upwards [hb,ht.eventually (fold_near hη hρ),ht.eventually
    (Metric.eventually_nhds_iff.mpr ⟨min η (min η₀ δ),by positivity,fun _ h => h⟩ :
      ∀ᶠ X in 𝓝 base, dist X base < min η (min η₀ δ)),order hk,
    hd.eventually_lt_const (lt_min hr hδ),eventually_mem_nhdsWithin] with ε hh hf hx ho hu he
  change 0 < ε at he
  rw [dist_eq_norm,lt_min_iff,lt_min_iff] at hx
  have h0 : localZero (Y ε) m₀ := zero _ _ _ _ _
  let d := Real.exp (-k/ε)
  have hd' : 0 < d := Real.exp_pos _
  have hg (β : ℝ) (hβ : |β| ≤ d) :
      closePair (rotate (Y ε) β) m₀ ρ ∧ β ∈ coexistence R (Y ε) m₀ 1 := by
    obtain ⟨_,hc',hk'⟩ := hp _ hx.2.2 β (hβ.trans_lt (lt_min_iff.mp hu).2) m₀ (h0.rotate β)
    exact ⟨(hh _ hβ).pair hc' hk',(hh _ hβ).coexist (ho _ _ _ _ _ hβ)
      (hβ.trans_lt (lt_min_iff.mp hu).1)⟩
  have hq : |(0:ℝ)| ≤ d := by simpa using hd'.le
  have hi : initial (Y ε) m₀ := .inl (by simpa using (hg _ hq).1.has)
  obtain ⟨m,hm,hg'⟩ := hl (Y ε) hx.2.1
  have hm' := hm.unique h0
  subst m
  obtain ⟨_,⟨σ,f,g,hf'⟩,_⟩ := hg' hi
  have hs : commonSense (Y ε) m₀ 1 := by simpa using ho a b τ (c ε) _ hq
  have hσ := hi.sense_eq hf'.1 hs
  subst σ
  have h₁ := (show -d ∈ Ioo f g by rw [← hf'.2.2.1]; exact (hg _ (by simp [abs_of_pos hd'])).2).1
  have h₂ := (show d ∈ Ioo f g by rw [← hf'.2.2.1]; exact (hg _ (by simp [abs_of_pos hd'])).2).2
  obtain ⟨_,hc'⟩ := hi.mark
  have hspec := focus a b τ (c ε) he
  exact ⟨⟨not_base h0 hc',hx.1⟩,hm,hspec,ratio_eq hspec,fun β hβ => (hg β hβ).1,
    f,g,hf',h₁,h₂,hf'.width,by change 2*d ≤ _; linarith only [h₁,h₂],hf h0 R f g hf'⟩

end DH5.Three
end
