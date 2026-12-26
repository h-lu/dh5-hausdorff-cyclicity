module

public import Solution.DispSigns

/-! ### Persistence of enclosure for nearby periodic trajectories -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X Y : QuadField} {m p v : Point} {σ α β : ℝ} {C D : Orbit}

theorem marked_by_heights (hc : IsPeriodicOrbit X C)
    (hh : ∀ n ∈ Metric.sphere (0:Point) 1, ∃ q ∈ C, 0 < form n (q-m)) : marked X m C := by
  refine ⟨hc,?_⟩
  obtain ⟨γ,rfl⟩ := exists_loop hc
  apply (Disk.strict_iff_inside γ).mp
  intro B
  let n : Point := (-B.v.2,B.v.1)
  have hn : n ≠ 0 := by
    intro e
    exact B.nonzero (Prod.ext (congrArg Prod.snd e) (neg_eq_zero.mp (congrArg Prod.fst e)))
  have hp := norm_pos_iff.mpr hn
  obtain ⟨_,⟨s,rfl⟩,he⟩ := hh (‖n‖⁻¹ • n) (by simp [norm_smul,inv_mul_cancel₀ hp.ne'])
  rw [form_scale] at he
  have hf := pos_of_mul_pos_right he (inv_pos.mpr hp).le
  refine ⟨s,sub_pos.mp ?_⟩
  rw [← B.y_sub]
  dsimp [n,form] at hf
  dsimp [FourCycles.Frame.y,FourCycles.wedge]
  linarith only [hf]

theorem Travel.mem {q : Point} {t : ℝ} (h : Travel X p q t)
    (hc : IsPeriodicOrbit X C) (hp : p ∈ C) : q ∈ C := by
  obtain ⟨γ,_,h₀,hm⟩ := exists_isMinimalPeriodParam hc p hp
  have he : q = γ t := h.unique ⟨h.1,γ,fun s _ => hm.2.1 s,h₀,rfl⟩
  rw [he,hm.2.2.2.1]
  exact mem_range_self _

theorem marked.nearby (hc : marked X m C) (hp : p ∈ C) :
    ∀ᶠ z : QuadField × Point in 𝓝 (X,p), ∀ D, IsPeriodicOrbit z.1 D → z.2 ∈ D →
      marked z.1 m D := by
  obtain ⟨γ,T,h₀,hm⟩ := exists_isMinimalPeriodParam hc.1 p hp
  have hT := hm.1
  obtain ⟨φ⟩ := exists_quadFlow (X₀ := X) (a := -1) (b := T+1) (by norm_num)
    (by linarith) h₀ (fun t _ => hm.2.1 t)
  have hh : ∀ᶠ z : QuadField × Point in 𝓝 (X,p), ∀ n ∈ Metric.sphere (0:Point) 1,
      ∃ t ∈ Ioc 0 T, 0 < form n (φ.flow z t-m) := by
    apply (isCompact_sphere (0:Point) 1).eventually_forall_of_forall_eventually
    intro n hn
    have he : n ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨hr,hq⟩ := rad_hit hc.2 he
    rw [hm.2.2.2.1] at hq hr
    obtain ⟨s,hs⟩ := hq
    obtain ⟨t,ht,heq⟩ := (show Periodic γ T from hm.2.2.1).exists_mem_Ioc hT s 0
    simp only [zero_add] at ht
    have hi : t ∈ Ioo (-1:ℝ) (T+1) :=
      ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    have hu : 0 < form n (φ.flow (X,p) t-m) := by
      rw [φ.flow_self _ (Ioo_subset_Icc_self hi),← heq,hs,add_sub_cancel_left,form_smul]
      apply mul_pos (inv_pos.mpr hr)
      simpa [sizeSq,form,pow_two] using sizeSq_pos he
    have hf : ContinuousAt (fun z : (QuadField × Point) × Point =>
        form z.2 (φ.flow z.1 t-m)) ((X,p),n) := by
      have hg : ContinuousAt (fun z : (QuadField × Point) × Point =>
          φ.flow z.1 t) ((X,p),n) :=
        (φ.flow_joint_contDiffAt t hi).continuousAt.tendsto.comp
          (f := fun z : (QuadField × Point) × Point => (t,z.1)) (g := fun q : ℝ × QuadField × Point => φ.flow q.2 q.1)
          (tendsto_const_nhds.prodMk_nhds continuousAt_fst.tendsto)
      unfold form
      fun_prop
    exact (hf.eventually (lt_mem_nhds hu)).mono fun _ h => ⟨t,ht,h⟩
  filter_upwards [hh,φ.flow_zero,φ.flow_hasDerivAt] with z hz hz' hz'' D hd hq
  apply marked_by_heights hd
  intro n hn
  obtain ⟨t,ht,he⟩ := hz n hn
  have hv : Travel z.1 z.2 (φ.flow z t) t :=
    ⟨ht.1,φ.flow z,fun s hs => hz'' s
      ⟨by linarith only [hs.1],by linarith only [hs.2,ht.2]⟩,hz',rfl⟩
  exact ⟨_,hv.mem hd hq,he⟩

end DH5
end
