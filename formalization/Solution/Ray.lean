module

public import Solution.FocusBounds

/-! ### Reciprocal radii and the supporting functional at the hit -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

def form (n p : Point) : ℝ := n.1 * p.1 + n.2 * p.2

theorem form_smul (n p : Point) (r : ℝ) : form n (r • p) = r * form n p := by
  dsimp [form]; ring

theorem form_add (n u v : Point) : form n (u + v) = form n u + form n v := by
  dsimp [form]; ring

theorem form_sub (n u v : Point) : form n (u - v) = form n u - form n v := by
  dsimp [form]; ring

theorem form_neg (n p : Point) : form n (-p) = - form n p := by
  dsimp [form]; ring

theorem form_scale (a : ℝ) (n p : Point) : form (a • n) p = a * form n p := by
  dsimp [form]; ring

variable {X : QuadField} {m p v : Point} {C : Orbit}

theorem ray_hit (hm : inside C m) (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ m + r⁻¹ • v ∈ C := by
  obtain ⟨A,rfl⟩ := FourCycles.Frame.exists_frame v hv
  let B : FourCycles.Frame := ⟨-A.w,A.v,by
    rw [← A.det]
    dsimp [FourCycles.wedge]
    ring⟩
  obtain ⟨s,hs,h⟩ := B.surrounds_ray hm 1 (by norm_num)
  refine ⟨s⁻¹, inv_pos.mpr hs,?_⟩
  rw [inv_inv]
  have he : B.point (B.x m) (B.y m + 1*s) = m + s • A.v := by
    calc
      _ = B.point (B.x m) (B.y m) + s • A.v := by
        ext <;> dsimp [B,FourCycles.Frame.point] <;> ring
      _ = _ := by rw [B.point_xy]
  rwa [he] at h

open Classical in
/-- Reciprocal of the radial intersection parameter. It is zero at the zero vector. -/
def rad (C : Orbit) (m v : Point) : ℝ :=
  if h : inside C m ∧ v ≠ 0 then (ray_hit h.1 h.2).choose else 0

theorem rad_hit (hm : inside C m) (hv : v ≠ 0) :
    0 < rad C m v ∧ m + (rad C m v)⁻¹ • v ∈ C := by
  rw [rad,dite_eq_left ⟨hm,hv⟩]
  exact (ray_hit hm hv).choose_spec

@[simp] theorem rad_zero (C : Orbit) (m : Point) : rad C m 0 = 0 := by simp [rad]

theorem rad_nonneg (hm : inside C m) (v : Point) : 0 ≤ rad C m v := by
  by_cases hv : v = 0
  · simp [hv]
  exact (rad_hit hm hv).1.le

/-- The affine functional z ↦ n·(z-m) equals one at the point of contact. -/
structure Support (X : QuadField) (C : Orbit) (m p n : Point) : Prop where
  hit : p ∈ C
  level : form n (p-m) = 1
  below : ∀ q ∈ disk C, form n (q-m) ≤ 1
  strict : ∀ q ∈ disk C, q ≠ p → form n (q-m) < 1
  tangent : form n (X.eval p) = 0

theorem support_exists (h : marked X m C) (hp : p ∈ C) : ∃ n, Support X C m p n := by
  obtain ⟨γ,rfl⟩ := exists_loop h.1
  obtain ⟨t,rfl⟩ := hp
  have hn : ¬ inside (range γ.z) (γ.z t) := fun he => he.1 (mem_range_self t)
  rw [← Disk.strict_iff_inside γ] at hn
  push Not at hn
  obtain ⟨B,hB⟩ := hn
  obtain ⟨u,hu⟩ := (Disk.strict_iff_inside γ).mpr h.2 B
  let k := B.y (γ.z t) - B.y m
  have hk : 0 < k := sub_pos.mpr (hu.trans_le (hB u))
  let n : Point := (-B.v.2/k,B.v.1/k)
  have eq (w : Point) : form n w = B.y w / k := by
    dsimp [n,form,FourCycles.Frame.y,FourCycles.wedge]
    ring
  refine ⟨n,mem_range_self t,?_,?_,?_,?_⟩
  · rw [eq,B.y_sub]; exact div_self hk.ne'
  · intro q hq
    rw [eq,B.y_sub,div_le_iff₀ hk,one_mul]
    exact sub_le_sub (Disk.bound γ B hB hq).1 le_rfl
  · intro q hq hne
    rw [eq,B.y_sub,div_lt_iff₀ hk,one_mul]
    have hh := Disk.bound γ B hB hq
    exact sub_lt_sub_right (hh.1.lt_of_ne (mt hh.2 hne)) _
  · rw [eq,← eval_asField,(B.height_max γ hB).1,zero_div]

namespace Support
variable {n : Point}

theorem le_rad (hs : Support X C m p n) (hm : inside C m) (v : Point) :
    form n v ≤ rad C m v := by
  by_cases hv : v = 0
  · simp [hv,form]
  obtain ⟨hr,hh⟩ := rad_hit hm hv
  have h := hs.below _ (Or.inl hh)
  rw [add_sub_cancel_left,form_smul,inv_mul_le_iff₀ hr,mul_one] at h
  exact h

theorem ray_level {r : ℝ} (hs : Support X C m (m + r⁻¹ • v) n) (hr : 0 < r) :
    form n v = r := by
  have h := hs.level
  rw [add_sub_cancel_left,form_smul] at h
  field_simp at h
  exact h

theorem contact_ode {r : ℝ} (hs : Support X C m (m + r⁻¹ • v) n)
    (hr : 0 < r) (he : X.eval m = 0) :
    r * form n (X.fderivCLM m v) + form n (quad X v) = 0 := by
  have h := hs.tangent
  rw [eval_add,he,zero_add,map_smul,quad_smul,form_add,form_smul,form_smul] at h
  field_simp at h
  linarith only [h]
end Support

theorem rad_unique (h : marked X m C) {r : ℝ} (hr : 0 < r)
    (hh : m + r⁻¹ • v ∈ C) : rad C m v = r := by
  have hv : v ≠ 0 := by
    intro he
    simp only [he,smul_zero,add_zero] at hh
    exact h.2.1 hh
  obtain ⟨n,hn⟩ := support_exists h hh
  obtain ⟨hr',hp⟩ := rad_hit h.2 hv
  obtain ⟨n',hn'⟩ := support_exists h hp
  have hu := hn'.below _ (Or.inl hh)
  rw [add_sub_cancel_left,form_smul,hn'.ray_level hr',inv_mul_le_iff₀ hr,mul_one] at hu
  exact le_antisymm hu ((hn.ray_level hr) ▸ hn.le_rad h.2 v)

theorem rad_smul (h : marked X m C) {r : ℝ} (hr : 0 < r) (v : Point) :
    rad C m (r • v) = r * rad C m v := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨hp,hh⟩ := rad_hit h.2 hv
  apply rad_unique h (mul_pos hr hp)
  rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hr.ne',mul_one]
  exact hh

theorem rad_radius (h : marked X m C) (hv : v ≠ 0) : rayRadius C m v (rad C m v)⁻¹ := by
  obtain ⟨hp,hh⟩ := rad_hit h.2 hv
  refine ⟨inv_pos.mpr hp,hh,fun s hs hhit => ?_⟩
  rw [rad_unique h (v := v) (inv_pos.mpr hs) (by rwa [inv_inv]),inv_inv]

theorem rad_support (h : marked X m C) (hv : v ≠ 0) (he : X.eval m = 0) :
    ∃ n, form n v = rad C m v ∧ (∀ w, form n w ≤ rad C m w) ∧
      rad C m v * form n (X.fderivCLM m v) + form n (quad X v) = 0 := by
  obtain ⟨hr,hh⟩ := rad_hit h.2 hv
  obtain ⟨n,hn⟩ := support_exists h hh
  exact ⟨n,hn.ray_level hr,hn.le_rad h.2,hn.contact_ode hr he⟩

end DH5
end
