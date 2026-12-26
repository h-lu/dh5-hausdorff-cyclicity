module

public import Solution.ProfileHausdorff

/-! ### The three compact branch limits -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}
variable {f : ℝ} {F : Orbit}
variable {I O : ℝ → Orbit}

theorem approach_of_cap {G : ℝ → Orbit} {l : Filter ℝ} (hl : l ≤ 𝓝 α)
    (hs : sole (A.S α) C) (k : A.Mark y β D)
    (hh : ∀ᶠ t in l, A.Mark (span (G t) A.m) t (G t) ∧ span (G t) A.m ≤ y) :
    approaches G l (j '' C) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro u hu
  let s := fun t => span (G t) A.m
  have h := hh.filter_mono hu
  have hk : ∀ᶠ t in u, s t ∈ A.dom := h.mono fun _ ht => ht.1.mem
  obtain ⟨z,hz,_,_,ht,hr⟩ := limit_mark hk k (h.mono fun _ ht => ht.2)
  have he : A.g z = α := tendsto_nhds_unique
    (ht.congr' (f₂ := id) (h.mono fun _ ht => ht.1.value)) (tendsto_id'.mpr (hu.trans hl))
  have hc := mark hz
  have hf : A.cy z = C := (hs _).mp (he ▸ hc.cycle)
  subst C
  rw [← Profile.image_rad hc.cycle.1]
  exact hc.profile.hausdorff (M := A.Y) (h.mono fun _ ht =>
    ⟨⟨ht.1.profile,ht.1.small⟩,ht.1.cycle.1⟩) fun v =>
      (hr v).congr' (h.mono fun t ht => congrArg (fun E => rad E A.m v) ht.1.image)

namespace Arms
variable (h : A.Arms x f F I O)
include h

theorem inner_fold : approaches I (𝓝[>] f) (j '' F) := by
  apply approach_of_cap nhdsWithin_le_nhds (h.neutral h.eq_one).1 h.toMark
  filter_upwards [Ioo_mem_nhdsGT h.width_pos] with t ht
  exact ⟨h.left_mark (h.contained ht),(h.inner t (h.contained ht)).2.le⟩

theorem outer_fold : approaches O (𝓝[>] f) (j '' F) := by
  obtain ⟨a,ha,hb⟩ := exists_between h.width_pos
  have hm : a ∈ Ioo f (A.lastAngle x) := ⟨ha,hb⟩
  apply approach_of_cap nhdsWithin_le_nhds (h.neutral h.eq_one).1 (h.right_mark hm)
  filter_upwards [Ioo_mem_nhdsGT ha] with t ht
  have hk : t ∈ Ioo f (A.lastAngle x) := ⟨ht.1,ht.2.trans hb⟩
  exact ⟨h.right_mark hk,(h.right_order hk hm ht.2).le⟩

theorem inner_break : approaches I (𝓝[<] (A.lastAngle x)) (j '' I (A.lastAngle x)) := by
  apply approach_of_cap nhdsWithin_le_nhds (h.alone ⟨le_rfl,h.end_le⟩).1 h.toMark
  filter_upwards [Ioo_mem_nhdsLT h.width_pos] with t ht
  exact ⟨h.left_mark (h.contained ht),(h.inner t (h.contained ht)).2.le⟩
end Arms

end DH5.Sweep
end
