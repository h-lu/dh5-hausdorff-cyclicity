module

public import Solution.SweepApproach

/-! ### The outer limit is separated from the surviving attractor and cannot be regular -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem left_limit_of_antitone {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (h : AntitoneOn f (Ioo a b)) (hp : ∀ t ∈ Ioo a b, 0 ≤ f t) :
    ∃ r, Tendsto f (𝓝[<] b) (𝓝 r) := by
  have hb : BddBelow (f '' Ioo a b) := ⟨0,by rintro _ ⟨t,ht,rfl⟩; exact hp _ ht⟩
  refine ⟨sInf (f '' Ioo a b),tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro d hd
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact hd.trans_le (csInf_le hb (mem_image_of_mem _ ht))
  intro d hd
  obtain ⟨_,⟨t,ht,rfl⟩,ht'⟩ := exists_lt_of_csInf_lt ((nonempty_Ioo.mpr hab).image _) hd
  filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
  exact (h ht ⟨ht.1.trans hs.1,hs.2⟩ hs.1.le).trans_lt ht'

namespace Sweep.Arms
variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}
variable {f : ℝ} {F : Orbit}
variable {I O : ℝ → Orbit}

variable (h : A.Arms x f F I O)
include h

theorem outer_break : ∃ R : Point → ℝ, Profile.Closed (A.Y (A.lastAngle x)) A.m A.σ R ∧
    approaches O (𝓝[<] (A.lastAngle x)) (Profile.image A.m R) ∧
    Disjoint (j '' I (A.lastAngle x)) (Profile.image A.m R) ∧
    ¬ Profile.Full (A.Y (A.lastAngle x)) A.m A.σ R := by
  let b := A.lastAngle x
  have hp := h.width_pos
  have hm (v : Point) : AntitoneOn (fun t => rad (O t) A.m v) (Ioo f b) := by
    intro t ht s hs hts
    rcases hts.eq_or_lt with rfl|he
    · exact le_rfl
    exact (h.right_mark ht).ordered (h.right_mark hs) (h.right_order ht hs he).le v
  have hu (v : Point) := left_limit_of_antitone hp (hm v)
    (fun t ht => rad_nonneg (h.outer _ ht).1.1.2 v)
  choose R hr using hu
  let l := 𝓝[<] b
  have hh : ∀ᶠ t in l, A.Mark (span (O t) A.m) t (O t) :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hp)).mono fun _ ht => h.right_mark ht
  let u := Ultrafilter.of l
  have hl : ↑u ≤ l := Ultrafilter.of_le l
  have hv : Tendsto A.Y u (𝓝 (A.Y b)) :=
    ((spin_cont _ _).tendsto b).mono_left (hl.trans nhdsWithin_le_nhds)
  have hc : Profile.Closed (A.Y b) A.m A.σ R :=
    Profile.limit (r := fun t => rad (O t) A.m) hv
      ((hh.filter_mono hl).mono fun _ ht => ⟨⟨ht.profile,ht.small⟩,ht.full⟩)
      (fun v => (hr v).mono_left hl)
  have hf : ∀ v, R v ≤ rad F A.m v := by
    intro v
    apply le_of_tendsto (hr v)
    filter_upwards [Ioo_mem_nhdsLT hp] with t ht
    exact h.ordered (h.right_mark ht) (h.outer _ ht).2.le v
  have hi : b ∈ Ioc f A.U := ⟨hp,h.end_le⟩
  have hk := h.left_mark hi
  have hn := hk.nested h.toMark (h.inner _ hi).2
  have hd : Disjoint (j '' I b) (Profile.image A.m R) := by
    rw [← Profile.image_rad hk.cycle.1]
    exact (Profile.disjoint fun v hv => (hf v).trans_lt
      (hk.cycle.1.rad_cmp h.cycle.1 hn hv)).symm
  refine ⟨R,hc,hc.hausdorff (M := A.Y)
    (hh.mono fun _ ht => ⟨⟨ht.profile,ht.small⟩,ht.cycle.1⟩) hr,hd,?_⟩
  intro hfull
  obtain ⟨D,hD,he⟩ := hc.realize hfull A.sign (rotated_zero A.zero _)
  have he' := ((h.alone ⟨le_rfl,h.end_le⟩).1 D).mp hD
  change D = I b at he'
  rw [← he,Profile.image_rad hD.1,he'] at hd
  exact Set.disjoint_left.mp hd (mem_image_of_mem j hk.cycle.1.south_point)
    (mem_image_of_mem j hk.cycle.1.south_point)
end Sweep.Arms

end DH5
end
