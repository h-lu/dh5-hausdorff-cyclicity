module

public import Solution.SpinRatio
public import Solution.IntervalBound

/-! ### Every sufficiently small rotation scale has angles free of nonattractors -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem gap_scale (δ : ℝ) (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ 5*r < δ ∧ 5*r ≤ 1/8 ∧ 8*r < Real.pi ∧
      ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → ∀ a : ℝ, -5*r ≤ a → a+r ≤ 5*r →
        ∃ θ ∈ Icc a (a+r), ¬ nonattracting (rotate X θ) m := by
  obtain ⟨η,hη,hh⟩ := interval_bound (Real.pi/2) (by positivity)
  have ht := (log_error 1121).eventually_const_lt
    (show -Real.pi+Real.pi/2 < 0 by linarith [Real.pi_pos])
  have hm : 0 < min (min (δ/5) (η/5)) (min (1/40) (Real.pi/8)) := by positivity
  obtain ⟨r,⟨hr,hr'⟩,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hm)).and ht).exists
  simp only [lt_min_iff] at hr'
  have hs : 5*r ≤ 1/8 := by linarith [hr'.2.1]
  have hb : 5*r < η := by linarith [hr'.1.2]
  refine ⟨r,hr,by linarith [hr'.1.1],hs,by linarith [hr'.2.2],?_⟩
  have hε : ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → ratio X m ^ 2 < r := by
    refine (choices_iff (P := localZero) (Q := fun q => ratio q.1 q.2 ^ 2 < r)).mp ?_
    have hx : Tendsto Prod.fst (choices (𝓝 base) localZero) (𝓝 base) := choices_fst
    exact ((ratio_tends hx (mark_limit hx choices_prop).1).pow 2).eventually_lt_const
      (by simpa using hr)
  filter_upwards [trace_box,hε,Metric.ball_mem_nhds base hη] with X hx h₀ hX m hm a ha hb'
  by_contra! hn
  have hlt : a < a+r := lt_add_of_pos_right _ hr
  have hi : (Icc a (a+r)).Nonempty := nonempty_Icc.mpr hlt.le
  have hg (θ : ℝ) (hθ : θ ∈ Icc a (a+r)) : |θ| ≤ 5*r :=
    abs_le.mpr ⟨by linarith only [hθ.1,ha],hθ.2.trans hb'⟩
  obtain ⟨_,hp,hl⟩ := hh X m _ (by rwa [Metric.mem_ball,dist_eq_norm] at hX)
    hm ordConnected_Icc hi (fun θ hθ => (hg θ hθ).trans_lt hb)
    (by rwa [csInf_Icc hlt.le,csSup_Icc hlt.le]) hn
  rw [csSup_Icc hlt.le,csInf_Icc hlt.le,add_sub_cancel_left] at hl
  have hu : sSup ((fun θ => ratio (rotate X θ) m) '' Icc a (a+r)) ≤ Real.sqrt (1121*r) := by
    apply csSup_le (hi.image _)
    rintro _ ⟨θ,hθ,rfl⟩
    have hq := hg θ hθ
    apply Real.le_sqrt_of_sq_le
    exact ((hx m hm).ratio_bound (hq.trans hs)).trans (by linarith only [h₀ m hm,hq])
  exact he.not_ge ((mul_le_mul_of_nonpos_right hu (Real.log_nonpos hr.le (by linarith))).trans hl.le)

theorem sense.abs_mul {σ : ℝ} (hs : sense σ) (t : ℝ) : |σ*t| = |t| := by
  rcases hs with rfl|rfl <;> simp

theorem sense.invol {σ : ℝ} (hs : sense σ) (t : ℝ) : σ*(σ*t) = t := by
  rcases hs with rfl|rfl <;> simp

def Free (X : QuadField) (m : Point) (r : ℝ) : Prop :=
  ∀ σ, sense σ → ∀ a : ℝ, -5*r ≤ a → a+r ≤ 5*r →
    ∃ θ ∈ Icc a (a+r), ¬ nonattracting (spin X σ θ) m

theorem free_scale (δ : ℝ) (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ 5*r < δ ∧ 5*r ≤ 1/8 ∧ 8*r < Real.pi ∧
      ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → Free X m r := by
  obtain ⟨r,hr,ha,hb,hc,hh⟩ := gap_scale δ hδ
  refine ⟨r,hr,ha,hb,hc,?_⟩
  filter_upwards [hh] with X hx m hm σ hs a hl hu
  rcases hs with rfl|rfl
  · simpa [spin] using hx m hm a hl hu
  obtain ⟨t,ht,hw⟩ := hx m hm (-(a+r)) (by linarith) (by linarith)
  exact ⟨-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by simpa [spin]⟩

end DH5
end
