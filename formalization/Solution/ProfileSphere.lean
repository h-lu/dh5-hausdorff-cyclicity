module

public import Solution.SweepArms

/-! ### Reading direction and reciprocal radius from a point on the hemisphere -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem lift_pos (m : Point) {v : Point} (hv : v ≠ 0) (r : ℝ) : 0 < ‖liftRay m v r‖ := by
  rw [norm_pos_iff]
  intro he
  have hr : r = 0 := congrArg (fun q : Space => q 2) he
  apply hv
  subst r
  exact Prod.ext (by simpa [liftRay] using congrArg (fun q : Space => q 0) he)
    (by simpa [liftRay] using congrArg (fun q : Space => q 1) he)

namespace Profile
def sky (m : Point) (R : Point → ℝ) (v : Point) := unit (liftRay m v (R v))
def arc (m : Point) (R : Point → ℝ) (z : Circle) := sky m R (direction z)
def image (m : Point) (R : Point → ℝ) := range (arc m R)

theorem image_rad {X : QuadField} {C : Orbit} {m : Point} (h : marked X m C) :
    image m (rad C m) = j '' C := orbit_range h

variable {X : QuadField} {m : Point} {R S : Point → ℝ} {v : Point}

theorem sky_norm (hv : v ≠ 0) : ‖sky m R v‖ = 1 := by
  have hh := lift_pos m hv (R v)
  rw [sky,unit,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hh.ne']

theorem sky_height (m : Point) (R : Point → ℝ) (v : Point) :
    sky m R v 2 = ‖liftRay m v (R v)‖⁻¹ * R v := rfl

theorem recover (m : Point) (R : Point → ℝ) (v : Point) :
    (sky m R v 0 - sky m R v 2*m.1,sky m R v 1 - sky m R v 2*m.2) =
      ‖liftRay m v (R v)‖⁻¹ • v := by
  rw [sky,unit]
  generalize ‖liftRay m v (R v)‖⁻¹ = a
  rw [liftRay,vec_scale]
  ext <;> simp only [vec_first,vec_second,vec_last,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem read {z w : Circle} (he : arc m R z = arc m S w) :
    z = w ∧ R (direction z) = S (direction w) := by
  let a := ‖liftRay m (direction z) (R (direction z))‖⁻¹
  let b := ‖liftRay m (direction w) (S (direction w))‖⁻¹
  have ha : 0 < a := inv_pos.mpr (lift_pos _ (dir_ne _) _)
  have hb : 0 < b := inv_pos.mpr (lift_pos _ (dir_ne _) _)
  have hh : a • direction z = b • direction w := by
    unfold a b
    rw [← recover,← recover]
    unfold arc at he
    rw [he]
  have ht : a = b := by
    have ht := congrArg sizeSq hh
    simp only [sizeSq_smul,dir_size,mul_one] at ht
    nlinarith
  rw [← ht] at hh
  have hn := congrArg (fun q : Space => q 2) he
  change a*R (direction z) = b*S (direction w) at hn
  rw [← ht] at hn
  exact ⟨dir_inj (smul_right_injective _ ha.ne' hh),mul_left_cancel₀ ha.ne' hn⟩

theorem injective (m : Point) (R : Point → ℝ) : Injective (arc m R) :=
  fun _ _ he => (read he).1

theorem disjoint (h : ∀ v, v ≠ 0 → R v < S v) : Disjoint (image m R) (image m S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
  obtain ⟨rfl,he⟩ := read hw
  exact (h _ (dir_ne _)).ne he.symm

theorem arc_cont (h : Profile X m R) : Continuous (arc m R) :=
  continuous_iff_continuousAt.mpr fun z => (unit_cont (lift_pos m (dir_ne z) _).ne').tendsto.comp
    ((lift_cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      ((dir_cont.tendsto z).prodMk_nhds ((h.cont.comp dir_cont).tendsto z))))

theorem finite_point {σ : ℝ} (h : Closed X m σ R) :
    ∃ q ∈ image m R, 0 < q 2 := by
  obtain ⟨z,hz⟩ := exists_dir (v := down) (by norm_num [down,sizeSq])
  refine ⟨_,mem_range_self z,?_⟩
  rw [arc,hz,sky_height]
  exact mul_pos (inv_pos.mpr (lift_pos _ down_ne _)) (by linarith [h.small.2])
end Profile

end DH5
end
