module

public import Solution.SpinGraph

/-! ### The angular equation of a supporting profile -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def compass (t : ℝ) : Point := (Real.cos t,Real.sin t)

theorem compass_d (t : ℝ) : HasDerivAt compass (quarter (compass t)) t :=
  (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)

theorem compass_cont : Continuous compass :=
  continuous_iff_continuousAt.mpr fun t => (compass_d t).continuousAt

@[simp] theorem compass_size (t : ℝ) : sizeSq (compass t) = 1 := Real.cos_sq_add_sin_sq _

theorem compass_ne (t : ℝ) : compass t ≠ 0 := by
  intro he
  have h := compass_size t
  simp [he,sizeSq] at h

theorem compass_period : Periodic compass (2*Real.pi) :=
  fun t => Prod.ext (Real.cos_periodic t) (Real.sin_periodic t)

theorem compass_arg (z : Circle) : compass (z : ℂ).arg = direction z := by
  exact Prod.ext (by simpa [compass,direction] using Complex.norm_mul_cos_arg (z:ℂ))
    (by simpa [compass,direction] using Complex.norm_mul_sin_arg (z:ℂ))

theorem compass_all {v : Point} (hv : v ≠ 0) :
    ∃ (t r : ℝ), 0 < r ∧ r • compass t = v := by
  obtain ⟨z,r,hr,he⟩ := polar hv
  exact ⟨_,_,inv_pos.mpr hr,by rw [compass_arg,he]⟩

theorem det_scale (x y : ℝ) (v w : Point) : det2 (x • v) (y • w) = x*y*det2 v w := by
  dsimp [det2]; ring

theorem resolve_unit {v : Point} (hv : sizeSq v = 1) (u : Point) :
    form v u • v + det2 v u • quarter v = u := by
  unfold sizeSq at hv
  ext <;> dsimp [form,det2,quarter]
  · linear_combination u.1*hv
  linear_combination u.2*hv

namespace Profile
def radial (X : QuadField) (m : Point) (R : Point → ℝ) (v : Point) := form v (vel X m R v)
def atRay (m : Point) (R : Point → ℝ) (v : Point) := m+(R v)⁻¹ • v
def Full (X : QuadField) (m : Point) (σ : ℝ) (R : Point → ℝ) : Prop :=
  ∀ v, v ≠ 0 → 0 < R v ∧ 0 < σ*ang X m R v

variable {X : QuadField} {m v : Point} {σ : ℝ} {R : Point → ℝ}
variable (h : Profile X m R)
include h

theorem zero_ang (he : ang X m R v = 0) : R v • vel X m R v = 0 := by
  obtain ⟨n,hn,_,ht⟩ := h.support v
  change form n (vel X m R v) = 0 at ht
  rw [← hn]
  unfold ang det2 at he
  unfold form at hn ht ⊢
  ext <;> dsimp
  · linear_combination v.1*ht - n.2*he
  linear_combination v.2*ht + n.1*he

theorem radius_d {t : ℝ} (ha : ang X m R (compass t) ≠ 0) :
    HasDerivAt (fun s => R (compass s))
      (-(R (compass t))*radial X m R (compass t)/ang X m R (compass t)) t := by
  convert h.derivative (compass_d t) ha using 1
  dsimp [N,det2,quarter,radial,form]; ring

theorem curve_d (hz : X.eval m = 0) {t : ℝ}
    (hr : 0 < R (compass t)) (ha : ang X m R (compass t) ≠ 0) :
    HasDerivAt (fun s => atRay m R (compass s))
      ((R (compass t)/ang X m R (compass t)) • X.eval (atRay m R (compass t))) t := by
  have he : vel X m R (compass t) = R (compass t)^2 • X.eval (atRay m R (compass t)) :=
    lifted_eq hz hr
  have hh := resolve_unit (compass_size t) (vel X m R (compass t))
  change radial X m R (compass t) • compass t +
    ang X m R (compass t) • quarter (compass t) = _ at hh
  convert ((((h.radius_d ha).inv hr.ne').smul (compass_d t)).const_add m) using 1
  · rfl
  rw [he] at hh
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.inv_apply,
    smul_eq_mul] <;> field_simp
  · have h' := congrArg Prod.fst hh
    dsimp at h'; linarith only [h']
  have h' := congrArg Prod.snd hh
  dsimp at h'; linarith only [h']
end Profile

end DH5
end
