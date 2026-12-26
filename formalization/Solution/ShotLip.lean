module

public import Solution.ShotUniform

/-! ### Local Lipschitz estimates with both arguments varying -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {F : E → ℝ}

theorem local_lip (hf : ContDiffAt ℝ 1 F p) :
    ∀ᶠ w in (atTop : Filter ℝ) ×ˢ 𝓝 (p,p), |F w.2.1-F w.2.2| ≤ w.1 * dist w.2.1 w.2.2 := by
  obtain ⟨M,U,hu,hh⟩ := hf.exists_lipschitzOnWith
  have he : ∀ᶠ z in 𝓝 (p,p), z.1 ∈ U ∧ z.2 ∈ U :=
    (continuousAt_fst.eventually (eventually_mem_set.mpr hu)).and
    (continuousAt_snd.eventually (eventually_mem_set.mpr hu))
  filter_upwards [(eventually_ge_atTop (M:ℝ)).prod_mk he] with w hw
  have hd := hh.dist_le_mul _ hw.2.1 _ hw.2.2
  rw [Real.dist_eq] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right hw.1 dist_nonneg)

theorem joint_lip {ι : Type} {l : Filter ι} {k : ι → ℝ} {u v : ι → E}
    (hf : ContDiffAt ℝ 1 F p) (hk : Tendsto k l atTop)
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 p)) :
    ∀ᶠ i in l, |F (u i)-F (v i)| ≤ k i * dist (u i) (v i) :=
  (hk.prodMk (hu.prodMk_nhds hv)).eventually (local_lip hf)

omit [NormedSpace ℝ E] in
theorem joint_bound {ι : Type} {l : Filter ι} {k : ι → ℝ} {u : ι → E}
    (hf : ContinuousAt F p) (hk : Tendsto k l atTop) (hu : Tendsto u l (𝓝 p)) :
    ∀ᶠ i in l, |F (u i)| ≤ k i := (hk.prodMk hu).eventually (large_of_cont hf)

theorem tilt_dist (c e d : ℝ) : dist (c,e,d) (c,e,(0:ℝ)) = |d| := by
  simp [Prod.dist_eq]

theorem Close.flat {c e d δ : ℝ} (h : Close δ (c,e,d)) : Close δ (c,e,0) :=
  ⟨h.1,h.2.1,by simpa using (abs_nonneg d).trans h.2.2⟩

end DH5.Three
end
