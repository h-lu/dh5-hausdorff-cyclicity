module

public import Solution.DiagramWindow

/-! ### Sharp logarithmic upper bound at the initial spectral ratio -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {m : Point} {R η a b : ℝ}

theorem IntervalAt.bound_ratios (h : IntervalAt X m a b) (hs : TraceBox X m) (hw : b-a ≤ 1/8) :
    sSup ((fun t => ratio (rotate X t) m) '' Ioo a b) ≤
      ratio X m + Real.sqrt (224*(b-a)) := by
  apply csSup_le ((nonempty_Ioo.mpr h.pos).image _)
  rintro _ ⟨t,ht,rfl⟩
  have hg := h.angle ht
  have hh := hs.ratio_bound (hg.le.trans hw)
  have hp := sub_pos.mpr h.pos
  have hr : 0 ≤ ratio X m := by unfold ratio; positivity
  have he := Real.sq_sqrt (by positivity : 0 ≤ 224*(b-a))
  nlinarith only [he,hh,hg,hr,Real.sqrt_nonneg (224*(b-a)),
    mul_nonneg hr (Real.sqrt_nonneg (224*(b-a)))]

theorem interval_sharp_upper (ξ : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → ∀ a b, IntervalAt X m a b →
      ratio X m * Real.log (b-a) < -Real.pi + ξ := by
  obtain ⟨ε,hε,hh⟩ := interval_bound (ξ/2) (half_pos hξ)
  obtain ⟨δ,hδ,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((log_error 224).eventually_const_lt (show -ξ/2 < 0 by linarith))
  have hδ' : 0 < δ := hδ
  filter_upwards [trace_box,IntervalAt.small (min ε (min δ (1/8))) (by positivity),
    Metric.ball_mem_nhds base hε] with X hs hk hx m hm a b h
  obtain ⟨ha,hb,hc⟩ := (show b-a < ε ∧ b-a < δ ∧ b-a < 1/8 by
    simpa only [lt_min_iff] using hk m hm a b h)
  have hl := h.pos
  have hp := sub_pos.mpr hl
  obtain ⟨_,_,he⟩ := hh X m (Ioo a b) (by rwa [Metric.mem_ball,dist_eq_norm] at hx)
    hm ordConnected_Ioo (nonempty_Ioo.mpr hl) (fun _ ht => (h.angle ht).trans ha)
    (by rwa [csInf_Ioo hl,csSup_Ioo hl]) h.cycles
  rw [csSup_Ioo hl,csInf_Ioo hl] at he
  have hu := mul_le_mul_of_nonpos_right (h.bound_ratios (hs _ hm) hc.le)
    (Real.log_nonpos hp.le (by linarith only [hc]))
  have hv : -ξ/2 < Real.sqrt (224*(b-a))*Real.log (b-a) := hg ⟨hp,hb⟩
  linarith only [he,hu,hv]

def UpperLog (R : ℝ) : Prop :=
  ∀ ξ > 0, ∃ η > 0, ∀ X m w, near X η → localZero X m → initial X m → width R X m w →
    0 < ratio X m ∧ 0 < w ∧ ratio X m*Real.log w < -Real.pi+ξ

def LowerLog (R : ℝ) : Prop :=
  ∀ ξ > 0, ∀ η > 0, ∃ X m w, near X η ∧ source X m ∧ hasPair X m ∧ width R X m w ∧
    0 < ratio X m ∧ 0 < w ∧ -Real.pi-ξ < ratio X m*Real.log w

theorem rotationLaw.upper (h : rotationLaw R η) (hη : 0 < η) : UpperLog R := by
  intro ξ hξ
  obtain ⟨δ,hδ,hh⟩ := eventually_ball (interval_sharp_upper ξ hξ)
  refine ⟨min η δ,lt_min hη hδ,fun X m w hx hm hi hw => ?_⟩
  obtain ⟨he,a,b,hb,rfl⟩ := h.window (lt_min_iff.mp hx.2).1 hm hi hw
  exact ⟨he,sub_pos.mpr hb.pos,hh _ (lt_min_iff.mp hx.2).2 m hm _ _ hb⟩

theorem sharpLog.exp {R : ℝ} (h : sharpLog R) : exponentialBounds R := by
  constructor
  · intro k hk
    obtain ⟨η,hη,hh⟩ := h.1 (Real.pi-k) (sub_pos.mpr hk.2)
    refine ⟨η,hη,fun X m w hx hm hi hw => ?_⟩
    obtain ⟨he,hp,hl⟩ := hh X m w hx hm hi hw
    rw [← Real.log_le_iff_le_exp hp,le_div_iff₀ he]
    linarith
  intro k hk η hη
  obtain ⟨X,m,w,hx,hm,hi,hw,he,hp,hl⟩ := h.2 (k-Real.pi) (sub_pos.mpr hk) η hη
  refine ⟨X,m,w,hx,hm,hi,hw,he,?_⟩
  rw [← Real.le_log_iff_exp_le hp,div_le_iff₀ he]
  linarith

theorem rotationLaw.sharp (h : rotationLaw R η) (hη : 0 < η) (hl : LowerLog R) :
    sharpLog R ∧ exponentialBounds R :=
  let hh : sharpLog R := ⟨h.upper hη,hl⟩
  ⟨hh,hh.exp⟩

end DH5
end
