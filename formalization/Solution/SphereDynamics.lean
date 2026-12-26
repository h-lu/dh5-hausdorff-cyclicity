module

public import Solution.SphereDifferential

/-! ### The compactified equation including at zero angular speed -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Profile

variable {X : QuadField} {m : Point} {R : Point → ℝ} {θ : ℝ → ℝ} {t : ℝ}
    {v : ℝ → Point}

theorem rate (X : QuadField) (m : Point) (R : Point → ℝ) (a : ℝ) :
    speed X m R a = ang X m R (compass a) / ‖liftRay m (compass a) (R (compass a))‖ := rfl

theorem radius_time (h : Profile X m R) (ht : HasDerivAt θ (speed X m R (θ t)) t) :
    HasDerivAt (fun s => R (compass (θ s)))
      (-R (compass (θ t))*radial X m R (compass (θ t)) /
      ‖liftRay m (compass (θ t)) (R (compass (θ t)))‖) t := by
  let w := compass (θ t)
  have hn := lift_pos m (compass_ne (θ t)) (R w)
  by_cases ha : ang X m R w = 0
  · have hd : speed X m R (θ t) = 0 := by rw [rate,show ang X m R (compass (θ t)) = 0 from ha,zero_div]
    rw [hd] at ht
    have hh := (compass_d _).scomp t ht
    rw [zero_smul] at hh
    have hu : R w*radial X m R w = 0 := by
      rw [radial,← form_smul,h.zero_ang ha]; simp [form]
    rw [neg_mul,show R (compass (θ t))*radial X m R (compass (θ t)) = 0 from hu,
      neg_zero,zero_div]
    exact lip_d_zero h.lip hh
  convert (h.radius_d ha).comp t ht using 1
  · rfl
  rw [rate,div_mul_div_comm]
  change -R w*radial X m R w / ‖liftRay m w (R w)‖ =
    _ * ang X m R w / (ang X m R w * ‖liftRay m w (R w)‖)
  field_simp; rfl

theorem lift_time (h : Profile X m R) (hz : X.eval m = 0)
    (ht : HasDerivAt θ (speed X m R (θ t)) t) :
    let u := fun s => liftRay m (compass (θ s)) (R (compass (θ s)))
    HasDerivAt u (‖u t‖⁻¹ • (homog X (u t)-radial X m R (compass (θ t)) • u t)) t := by
  let w := compass (θ t)
  let D := ‖liftRay m w (R w)‖
  have hn : 0 < D := lift_pos m (compass_ne _) _
  have hd := (compass_d _).scomp t ht
  have hr := h.radius_time ht
  have he : form w (vel X m R w) • w + det2 w (vel X m R w) • quarter w =
      vel X m R w := resolve_unit (compass_size _) _
  change radial X m R w • w + ang X m R w • quarter w = _ at he
  dsimp only
  convert vec_d ((d_fst hd).add (hr.mul_const m.1)) ((d_snd hd).add (hr.mul_const m.2)) hr using 1
  · rfl
  rw [homog_lift hz,rate]
  change D⁻¹ • (vec (vel X m R w).1 (vel X m R w).2 0 - radial X m R w • liftRay m w (R w)) =
    vec (((ang X m R w/D) • quarter w).1 + -R w*radial X m R w/D*m.1)
      (((ang X m R w/D) • quarter w).2 + -R w*radial X m R w/D*m.2)
      (-R w*radial X m R w/D)
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  apply PiLp.ext
  intro i
  fin_cases i <;> dsimp [liftRay,vec] <;> field_simp
  · dsimp at h₁; linarith only [h₁]
  · dsimp at h₂; linarith only [h₂]
  ring

theorem sky_time (h : Profile X m R) (hz : X.eval m = 0)
    (ht : HasDerivAt θ (speed X m R (θ t)) t) :
    HasDerivAt (fun s => sky m R (compass (θ s)))
      (compactField X (sky m R (compass (θ t)))) t := by
  rw [sphere_field,sky,unit,homog_scale]
  exact unit_d (lift_pos m (compass_ne _) _) (h.lift_time hz ht)

end DH5.Profile
end
