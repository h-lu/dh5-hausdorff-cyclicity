module

public import Solution.RadialLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! ### The spherical chart and ray parametrizations -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

@[simp] theorem vec_first (x y z : ℝ) : vec x y z 0 = x := rfl
@[simp] theorem vec_second (x y z : ℝ) : vec x y z 1 = y := rfl
@[simp] theorem vec_last (x y z : ℝ) : vec x y z 2 = z := rfl

theorem vec_norm (x y z : ℝ) :
    ‖vec x y z‖ = Real.sqrt (x^2+y^2+z^2) := by
  simp [EuclideanSpace.norm_eq,Fin.sum_univ_succ,vec,Real.norm_eq_abs,add_assoc]

theorem vec_scale (r x y z : ℝ) : r • vec x y z = vec (r*x) (r*y) (r*z) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem vec_cont {α : Type*} [TopologicalSpace α] {x y z : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun a => vec (x a) (y a) (z a)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

def unit (q : Space) := ‖q‖⁻¹ • q

theorem unit_smul {r : ℝ} (hr : 0 < r) (q : Space) : unit (r • q) = unit q := by
  rw [unit,unit,norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_smul,mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ hr.ne',mul_one]

theorem unit_of_norm {q : Space} (h : ‖q‖ = 1) : unit q = q := by simp [unit,h]

theorem unit_cont {q : Space} (h : ‖q‖ ≠ 0) : ContinuousAt unit q :=
  (continuousAt_id.norm.inv₀ h).smul continuousAt_id

theorem j_eq (p : Point) : j p = unit (vec p.1 p.2 1) := by
  rw [j,unit,vec_norm,one_pow,show 1 + p.1^2 + p.2^2 = p.1^2 + p.2^2 + 1 by ring]

theorem j_cont : Continuous j := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [show j = unit ∘ (fun p : Point => vec p.1 p.2 1) from funext j_eq]
  have hc : Continuous (fun p : Point => vec p.1 p.2 1) :=
    vec_cont continuous_fst continuous_snd continuous_const
  exact (unit_cont (q := vec p.1 p.2 1) (by rw [vec_norm]; positivity)).comp
    (f := fun p : Point => vec p.1 p.2 1) hc.continuousAt

theorem j_height (p : Point) : 0 < j p 2 := by
  rw [j,vec_scale,vec_last]
  positivity

theorem j_affine (p : Point) : j p 0 = j p 2 * p.1 ∧ j p 1 = j p 2 * p.2 := by
  simp [j,vec_scale]

def direction (z : Circle) : Point := ((z : ℂ).re,(z : ℂ).im)

theorem dir_size (z : Circle) : sizeSq (direction z) = 1 := by
  simpa only [sizeSq,direction,pow_two, Complex.normSq_apply] using Circle.normSq_coe z

theorem dir_ne (z : Circle) : direction z ≠ 0 := by
  intro h
  have hh := dir_size z
  simp [h,sizeSq] at hh

theorem dir_cont : Continuous direction :=
  (Complex.continuous_re.comp continuous_subtype_val).prodMk
    (Complex.continuous_im.comp continuous_subtype_val)

theorem dir_inj : Function.Injective direction := by
  intro z w h
  exact Circle.ext (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

theorem exists_dir {v : Point} (h : sizeSq v = 1) : ∃ z, direction z = v := by
  let z : ℂ := ⟨v.1,v.2⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_mk,← pow_two,← pow_two,← sizeSq,h,Real.sqrt_one]
  exact ⟨⟨z,show z ∈ Metric.sphere (0:ℂ) 1 by simpa using hz⟩,rfl⟩

theorem polar {w : Point} (hw : w ≠ 0) :
    ∃ (z : Circle) (r : ℝ), 0 < r ∧ r⁻¹ • direction z = w := by
  let a := Real.sqrt (sizeSq w)
  have ha : 0 < a := Real.sqrt_pos.2 (sizeSq_pos hw)
  have hh : sizeSq (a⁻¹ • w) = 1 := by
    rw [sizeSq_smul,inv_pow,show a^2 = sizeSq w from Real.sq_sqrt (sizeSq_pos hw).le,
      inv_mul_cancel₀ (sizeSq_pos hw).ne']
  obtain ⟨z,hz⟩ := exists_dir hh
  exact ⟨z,a⁻¹,inv_pos.mpr ha,by rw [inv_inv,hz,smul_inv_smul₀ ha.ne']⟩

/-- A homogeneous lift retains its meaning at r = 0. -/
def liftRay (m v : Point) (r : ℝ) : Space :=
  vec (v.1 + r*m.1) (v.2 + r*m.2) r

theorem lift_cont : Continuous (fun t : Point × Point × ℝ => liftRay t.1 t.2.1 t.2.2) := by
  apply vec_cont <;> fun_prop

theorem unit_lift (m v : Point) {r : ℝ} (hr : 0 < r) :
    unit (liftRay m v r) = j (m + r⁻¹ • v) := by
  rw [j_eq]
  conv => rhs; rw [← unit_smul hr,vec_scale]
  congr 1
  unfold liftRay
  dsimp
  rw [mul_one]
  congr 1 <;> field_simp <;> ring

def orbitMap (C : Orbit) (m : Point) (z : Circle) : Space :=
  unit (liftRay m (direction z) (rad C m (direction z)))

theorem orbit_range {X : QuadField} {m : Point} {C : Orbit} (h : marked X m C) :
    range (orbitMap C m) = j '' C := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨hr,hp⟩ := rad_hit h.2 (dir_ne z)
    exact ⟨_,hp,(unit_lift m _ hr).symm⟩
  · rintro ⟨p,hp,rfl⟩
    have hw : p - m ≠ 0 := sub_ne_zero.mpr fun he => h.2.1 (he ▸ hp)
    obtain ⟨z,r,hr,he⟩ := polar hw
    have he' : m + r⁻¹ • direction z = p := by rw [he,add_sub_cancel]
    refine ⟨z,?_⟩
    rw [orbitMap,rad_unique h hr (show m + r⁻¹ • direction z ∈ C by rwa [he']),
      unit_lift m _ hr,he']

end DH5
end
