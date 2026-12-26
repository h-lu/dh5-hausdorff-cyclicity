module

public import Solution.Passage
public import DRR.Ports.Scalar

/-! ### Existence through compact regions with inward boundary velocities -/

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped NNReal
namespace DH5.Scalar

variable {a b x : ℝ} {F : Eqn} {K : Set Point}

theorem clipped_extension (hk : IsCompact K) (hf : ∀ z ∈ K, DRR.Scalar.Nice F z) :
    ∃ (g : Point → ℝ) (L R : ℝ≥0),
      LipschitzWith L g ∧ (∀ z, ‖g z‖ ≤ R) ∧ EqOn g (uncurry F) K := by
  obtain ⟨L,hL⟩ := DRR.Scalar.Nice.compact_lip hk hf
  obtain ⟨f,hf,he⟩ := hL.extend_real
  obtain ⟨r,hr⟩ := hk.exists_bound_of_continuousOn hL.continuousOn
  let R := r.toNNReal
  refine ⟨DRR.Scalar.clip 0 (R:ℝ) ∘ f,1*L,R,(DRR.Scalar.clip_lip _ _).comp hf,?_,?_⟩
  · intro z
    simpa only [dist_zero_right,comp_apply] using DRR.Scalar.clip_mem R.coe_nonneg 0 (f z)
  intro z hz
  rw [comp_apply,← he hz]
  exact DRR.Scalar.clip_self (by rw [dist_zero_right]
                                 exact (hr z hz).trans (Real.le_coe_toNNReal _))

theorem on_compact (hab : a ≤ b) (x : ℝ) (hk : IsCompact K)
    (hf : ∀ z ∈ K, DRR.Scalar.Nice F z) :
    ∃ u : ℝ → ℝ, u a = x ∧ ContinuousOn u (Icc a b) ∧
      ∀ t ∈ Icc a b, (t,u t) ∈ K → HasDerivAt u (F t (u t)) t := by
  obtain ⟨g,L,R,hg,hR,he⟩ := clipped_extension hk hf
  let t₀ : Icc (a-1) (b+1) := ⟨a,by constructor <;> linarith⟩
  let A := ((R:ℝ)*max (b+1-a) (a-(a-1))).toNNReal
  have hp : IsPicardLindelof (Function.curry g) t₀ x A 0 R L := by
    constructor
    · intro t _
      have hl := hg.comp ((LipschitzWith.const t).prodMk (LipschitzWith.id (α := ℝ)))
      simpa [Function.curry,comp_def] using! hl.lipschitzOnWith (s := Metric.closedBall x (A:ℝ))
    · intro y _
      exact (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    · exact fun t _ y _ => hR (t,y)
    rw [NNReal.coe_zero,sub_zero]
    exact Real.le_coe_toNNReal _
  obtain ⟨u,hu,hv⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt u (g (t,u t)) t := by
    have hm := Icc_mem_nhds ((sub_one_lt _).trans_le ht.1) (ht.2.trans_lt (lt_add_one _))
    exact (hv t (mem_of_mem_nhds hm)).hasDerivAt hm
  refine ⟨u,hu,fun t ht => (hd t ht).continuousAt.continuousWithinAt,fun t ht hm => ?_⟩
  rw [← show g (t,u t) = F t (u t) from he hm]
  exact hd t ht

theorem confined (hab : a ≤ b) (hk : IsCompact K) (hf : ∀ z ∈ K, DRR.Scalar.Nice F z)
    (hx : (a,x) ∈ K)
    (step : ∀ t ∈ Ico a b, ∀ u : ℝ → ℝ, (t,u t) ∈ K → HasDerivAt u (F t (u t)) t →
      ∀ᶠ s in 𝓝[>] t, (s,u s) ∈ K) :
    ∃ u : ℝ → ℝ, u a = x ∧ ∀ t ∈ Icc a b, (t,u t) ∈ K ∧ HasDerivAt u (F t (u t)) t := by
  obtain ⟨u,hu,hc,hd⟩ := on_compact hab x hk hf
  have hs : Icc a b ⊆ {t | (t,u t) ∈ K} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · rw [inter_comm]
      exact (continuousOn_id.prodMk hc).preimage_isClosed_of_isClosed isClosed_Icc hk.isClosed
    · simpa [hu] using hx
    rintro t ⟨ht,ht'⟩
    exact step t ht' u ht (hd t (Ico_subset_Icc_self ht') ht)
  exact ⟨u,hu,fun t ht => ⟨hs ht,hd t ht (hs ht)⟩⟩

end DH5.Scalar
end
