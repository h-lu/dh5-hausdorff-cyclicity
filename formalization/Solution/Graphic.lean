module

public import Solution.Sphere

/-! ### An injective parametrization of the entire stationary graphic -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

def graphicMap (z : Circle) : Space :=
  vec (direction z).1 (max (direction z).2 0) (max (-(direction z).2) 0)

theorem graphic_cont : Continuous graphicMap :=
  vec_cont dir_cont.fst (dir_cont.snd.max continuous_const)
    (dir_cont.snd.neg.max continuous_const)

theorem graphic_compact_range : IsCompact (range graphicMap) := isCompact_range graphic_cont

theorem recover_dir (z : Circle) :
    (graphicMap z 0,graphicMap z 1 - graphicMap z 2) = direction z := by
  simp only [graphicMap,vec_first,vec_second,vec_last]
  rcases le_total 0 (direction z).2 with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem graphic_inj : Function.Injective graphicMap := by
  intro z w he
  apply dir_inj
  rw [← recover_dir z,← recover_dir w,he]

theorem graphic_norm (z : Circle) : ‖graphicMap z‖ = 1 := by
  rw [graphicMap,vec_norm]
  have hh := dir_size z
  unfold sizeSq at hh
  rcases le_total 0 (direction z).2 with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),hh]; norm_num
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),neg_sq]
  simpa using congrArg Real.sqrt hh

theorem graphic_lift (z : Circle) :
    liftRay m₀ (direction z) (Gauge.limit (direction z)) = graphicMap z := by
  simp only [liftRay,m₀,Gauge.limit,mul_zero,add_zero,mul_one,graphicMap]
  rcases le_total 0 (direction z).2 with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),add_neg_cancel]

theorem graphic_range : range graphicMap = graphic := by
  apply Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    rcases lt_or_ge (direction z).2 0 with h|h
    · left
      let r := Gauge.limit (direction z)
      have he : r = -(direction z).2 := max_eq_left (neg_nonneg.mpr h.le)
      have hr : 0 < r := he.symm ▸ neg_pos.mpr h
      apply subset_closure
      refine ⟨m₀ + r⁻¹ • direction z,?_,?_⟩
      · change 1 + r⁻¹ * (direction z).2 = 0
        rw [he,inv_neg,neg_mul,inv_mul_cancel₀ h.ne]
        ring
      · rw [← unit_lift m₀ _ hr,show liftRay m₀ (direction z) r = graphicMap z from graphic_lift z,
          unit_of_norm (graphic_norm z)]
    · right
      have hs := dir_size z
      unfold sizeSq at hs
      have hb : |(direction z).1| ≤ 1 := by
        nlinarith [sq_abs (direction z).1,sq_nonneg (direction z).2]
      refine ⟨Real.arccos (direction z).1,
        ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
      dsimp only
      rw [graphicMap,max_eq_left h,max_eq_right (neg_nonpos.mpr h),Real.sin_arccos,
        Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2,
        show 1-(direction z).1^2 = (direction z).2^2 by linarith only [hs],Real.sqrt_sq h]
  · apply union_subset
    · refine closure_minimal ?_ graphic_compact_range.isClosed
      rintro _ ⟨p,hp,rfl⟩
      change p.2 = 0 at hp
      have hn : p - m₀ ≠ 0 := sub_ne_zero.mpr fun e => by simp [e,m₀] at hp
      obtain ⟨z,r,hr,he⟩ := polar hn
      have he' : (direction z).2 = -r := by
        have hh := congrArg Prod.snd he
        change r⁻¹ * (direction z).2 = p.2-1 at hh
        rw [hp] at hh
        field_simp at hh
        linarith only [hh]
      have hh : m₀ + r⁻¹ • direction z = p := by rw [he,add_sub_cancel]
      have hr' : Gauge.limit (direction z) = r := by simp [Gauge.limit,he',hr.le]
      refine ⟨z,?_⟩
      conv => rhs; rw [← hh,← unit_lift _ _ hr,← hr',graphic_lift,unit_of_norm (graphic_norm z)]
    · rintro _ ⟨t,ht,rfl⟩
      have h := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
      refine ⟨Circle.exp t,?_⟩
      simp only [graphicMap,direction,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem graphic_compact : IsCompact graphic := graphic_range ▸ graphic_compact_range

theorem graphic_nonempty : graphic.Nonempty := graphic_range ▸ range_nonempty graphicMap

theorem graphic_zero (q : Space) (hq : q ∈ graphic) : compactField base q = 0 := by
  rw [← graphic_range] at hq
  obtain ⟨z,rfl⟩ := hq
  have hh := dir_size z
  unfold sizeSq at hh
  rcases le_total 0 (direction z).2 with h|h
  · rw [graphicMap,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [compactField,base,vec]
    · linear_combination -(direction z).1 * (direction z).2 * hh
    · linear_combination -(direction z).2^2 * hh
  rw [graphicMap,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [compactField,base,vec]

theorem graphic_jordan : singularJordan base graphic := by
  refine ⟨graphic_nonempty,graphic_compact,?_,⟨graphicMap,graphic_cont,graphic_inj,graphic_range⟩,
    graphic_nonempty.imp (fun q h => ⟨h,graphic_zero q h⟩),?_⟩
  · rw [← graphic_range]
    rintro _ ⟨z,rfl⟩
    exact ⟨graphic_norm z,le_max_right _ _⟩
  · intro q hq
    refine ⟨fun _ => q,rfl,fun t => ⟨hq,?_⟩⟩
    rw [graphic_zero q hq]
    exact hasDerivAt_const t q

theorem image_facts {X : QuadField} {C : Orbit} (h : IsPeriodicOrbit X C) :
    (j '' C).Nonempty ∧ IsCompact (j '' C) ∧ Metric.hausdorffEDist (j '' C) graphic ≠ ⊤ := by
  have hc := (periodicOrbit_isCompact h).image j_cont
  have hn : (j '' C).Nonempty := by
    obtain ⟨γ,rfl⟩ := exists_loop h
    exact (range_nonempty γ.z).image j
  exact ⟨hn,hc,Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hn graphic_nonempty
    hc.isBounded graphic_compact.isBounded⟩

end DH5
end
