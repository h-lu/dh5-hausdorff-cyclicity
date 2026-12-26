module

public import Solution.ProfileSphere

/-! ### From pointwise convergence of controlled gauges to Hausdorff convergence -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Profile

variable {ι : Type*} {l : Filter ι} {X : QuadField} {m : Point} {R : Point → ℝ}
  {C : ι → Orbit} {M : ι → QuadField}

theorem variable_ray (h : ∀ᶠ i in l, Profile (M i) m (rad (C i) m) ∧ SmallRadius (rad (C i) m))
    (hr : ∀ v, Tendsto (fun i => rad (C i) m v) l (𝓝 (R v)))
    {v : ι → Point} {w : Point} (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => rad (C i) m (v i)) l (𝓝 (R w)) := by
  have hd : Tendsto (fun i => 4*dist (v i) w) l (𝓝 0) := by
    simpa using (hv.dist (tendsto_const_nhds (x := w))).const_mul 4
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hr w).sub hd)
    (by simpa using (hr w).add hd)
  · filter_upwards [h] with i hi
    have hh := hi.1.diff w (v i)
    rw [dist_comm] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hi.2.1 (dist_nonneg (x := v i) (y := w))]
  filter_upwards [h] with i hi
  linarith only [hi.1.diff (v i) w,mul_le_mul_of_nonneg_right hi.2.1 (dist_nonneg (x := v i) (y := w))]

theorem hausdorff (hp : Profile X m R) (h : ∀ᶠ i in l,
      (Profile (M i) m (rad (C i) m) ∧ SmallRadius (rad (C i) m)) ∧ marked (M i) m (C i))
    (hr : ∀ v, Tendsto (fun i => rad (C i) m v) l (𝓝 (R v))) :
    Tendsto (fun i => Metric.hausdorffDist (j '' C i) (image m R)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ i in l, ∀ z ∈ (univ : Set Circle),
      dist (orbitMap (C i) m z) (arc m R z) < ε/2 := by
    apply eventually_compact isCompact_univ
    intro z _
    have hf : Tendsto Prod.fst (l ×ˢ 𝓝 z) l := tendsto_fst
    have hs : Tendsto Prod.snd (l ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    have hv := (dir_cont.tendsto z).comp hs
    have ht := variable_ray (M := M ∘ Prod.fst) (C := C ∘ Prod.fst)
      (hf.eventually (h.mono fun _ hi => hi.1)) (fun v => (hr v).comp hf) hv
    have hl := (lift_cont.tendsto _).comp
      ((tendsto_const_nhds (x := m)).prodMk_nhds (hv.prodMk_nhds ht))
    have hu := (unit_cont (lift_pos _ (dir_ne z) _).ne').tendsto.comp hl
    exact (hu.dist ((hp.arc_cont.tendsto _).comp hs)).eventually
      (gt_mem_nhds (by simp only [arc,sky,dist_self]; exact half_pos hε))
  filter_upwards [h,hh] with i hi hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg Metric.hausdorffDist_nonneg,← orbit_range hi.2,image]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · rintro _ ⟨z,rfl⟩
    exact ⟨_,mem_range_self z,(hu z trivial).le⟩
  rintro _ ⟨z,rfl⟩
  exact ⟨_,mem_range_self z,by rw [dist_comm]; exact (hu z trivial).le⟩

end DH5.Profile
end
