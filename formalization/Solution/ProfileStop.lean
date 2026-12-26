module

public import Solution.ProfileSpeed

/-! ### A nonregular limiting profile has a stopped direction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Profile

variable {X : QuadField} {m : Point} {R : Point → ℝ} {σ : ℝ}

theorem ang_hom (h : Profile X m R) {a : ℝ} (ha : 0 < a) (v : Point) :
    ang X m R (a • v) = a*a^2*ang X m R v := by
  have he : vel X m R (a • v) = a^2 • vel X m R v := by
    rw [vel,vel,liftedField,liftedField,h.hom a ha,map_smul,quad_smul,
      smul_add,smul_smul,smul_smul]
    rw [show a*R v*a = a^2*R v by ring]
  rw [ang,he,det_scale]; rfl

theorem radial_cont (h : Profile X m R) : Continuous (radial X m R) :=
  form_cont.comp (continuous_id.prodMk h.vel_cont)

theorem nonzero_radius (h : Profile X m R) (ha : ∀ t, ang X m R (compass t) ≠ 0)
    {s : ℝ} (hs : 0 < R (compass s)) (t : ℝ) : 0 < R (compass t) := by
  let r := fun t => R (compass t)
  let a := fun t => -radial X m R (compass t) / ang X m R (compass t)
  have hc : Continuous a :=
    (h.radial_cont.comp compass_cont).neg.div (h.ang_cont.comp compass_cont) ha
  have hd (t : ℝ) : HasDerivAt r (a t*r t+0) t := by
    convert h.radius_d (ha t) using 1
    dsimp [r,a]; ring
  have he {x y : ℝ} (hxy : x ≤ y) : r y = Real.exp (∫ u in x..y, a u)*r x := by
    have hh := ode_integrating_factor (y := r) (b := fun _ => 0) hxy hc.continuousOn
      continuousOn_const (h.cont.comp compass_cont).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt) y (right_mem_Icc.mpr hxy)
    simpa using hh
  rcases le_total s t with hst|hst
  · exact (mul_pos (Real.exp_pos _) hs).trans_eq (he hst).symm
  exact pos_of_mul_pos_right (hs.trans_eq (he hst)) (Real.exp_pos _).le

theorem stopped (h : Closed X m σ R) (hs : sense σ) (hn : ¬ Full X m σ R) :
    ∃ t, ang X m R (compass t) = 0 := by
  by_contra! ha
  obtain ⟨z,hz⟩ := exists_dir (v := down) (by norm_num [down,sizeSq])
  have hd : 0 < R (compass (z:ℂ).arg) := by
    rw [compass_arg,hz]; linarith [h.small.2]
  have hσ : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  apply hn
  intro v hv
  obtain ⟨t,a,hh,rfl⟩ := compass_all hv
  refine ⟨by rw [h.hom _ hh]; exact mul_pos hh (h.nonzero_radius ha hd _),
    (h.sign _ hv).lt_of_ne ?_⟩
  rw [h.ang_hom hh]
  exact (mul_ne_zero hσ (mul_ne_zero (by positivity) (ha _))).symm

end DH5.Profile
end
