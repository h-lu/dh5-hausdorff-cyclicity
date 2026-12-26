module

public import Solution.Polar

/-! ### Divergence estimate on the actual trajectory -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart
open Polar

variable {p : Params} {C : Orbit} {s u α w K : ℝ}

theorem angular_eq (p : Params) (s : ℝ) (hu : u ≠ 0) (a : ℝ) :
    ang a (point s u) ((normalField p).eval (point s u)) =
      (den p s u/u) / (1+a*s^2) := by
  rw [ang,angle_eq p s hu]
  have hr : R a (point s u) = (1+a*s^2)/u^2 := by
    dsimp [R,point]
    field_simp
  rw [hr,div_div_eq_mul_div]
  congr 1
  field_simp

theorem radial_eq (p : Params) (s : ℝ) (hu : u ≠ 0) :
    radial (p.ε^2) (point s u) ((normalField p).eval (point s u)) =
      num p s u/u + p.ε^2*s*den p s u / (M p s*u) := by
  rw [eval p s hu]
  have hm := M_pos p s
  have hr : R (p.ε^2) (point s u) = M p s/u^2 := by
    dsimp [R,point,M]
    field_simp
  rw [radial,hr]
  dsimp [point]
  field_simp
  unfold M
  ring

theorem div_eq (p : Params) (s α : ℝ) (hu : u ≠ 0) :
    (normalField p).div (point s u) -
      (3+α)*radial (p.ε^2) (point s u) ((normalField p).eval (point s u)) =
      (Z p α s - (1+α)*u)/u := by
  rw [radial_eq p s hu]
  have hm := M_pos p s
  dsimp [Z,QuadField.div,normalField,point]
  field_simp
  unfold den num m₁ P gp
  ring

def control (p : Params) (α w K : ℝ) (z : Point) :=
  let v := (normalField p).eval z
  (3+α)*radial (p.ε^2) z v + (K*ang 1 z v - w*ang (p.ε^2) z v)

theorem div_le_control (h : marked (normalField p) 0 C) (he : Estimate p C α w K)
    (hu : Hit C s u) :
    (normalField p).div (point s u) ≤ control p α w K (point s u) := by
  have hb := he s u hu
  have hd : 0 < den p s u/u := div_pos_iff.mpr (mul_pos_iff.mp (hu.sign h))
  have hs : 0 < 1+s^2 := by positivity
  rw [score,mul_comm,← le_div_iff₀ hs] at hb
  have h' := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hb) hd.le
  dsimp only [control]
  rw [← sub_le_iff_le_add',div_eq p s α hu.1,angular_eq p s hu.1,angular_eq p s hu.1,
    one_mul,show 1+p.ε^2*s^2 = M p s by rfl]
  convert h' using 1
  · unfold value
    have := hu.1
    have := left_ne_zero_of_mul (hu.sign h).ne'
    field_simp
  ring

theorem point_of_ne {z : Point} (hz : z.1 ≠ 0) :
    point (z.2/z.1) z.1⁻¹ = z := by
  ext <;> dsimp [point] <;> field_simp

theorem cont_control {γ : ℝ → Point} (hc : Continuous γ) (hz : ∀ t, γ t ≠ 0)
    (hp : 0 < p.ε) (α w K : ℝ) :
    Continuous (fun t => control p α w K (γ t)) := by
  have hf : Continuous (fun t => (normalField p).eval (γ t)) := by
    unfold QuadField.eval; fun_prop
  have ha := cont_ang hc hf one_pos hz
  have hb := cont_ang hc hf (sq_pos_of_pos hp) hz
  have hr := cont_radial hc hf (sq_pos_of_pos hp) hz
  exact (continuous_const.mul hr).add ((continuous_const.mul ha).sub (continuous_const.mul hb))

theorem div_estimate (h : marked (normalField p) 0 C) (hp : 0 < p.ε) (he : Estimate p C α w K)
    {z : Point} (hz : z ∈ C) :
    (normalField p).div z ≤ control p α w K z := by
  have hne (q : Point) (hq : q ∈ C) (hx : q.1 ≠ 0) :
      (normalField p).div q ≤ control p α w K q := by
    rw [← point_of_ne hx]
    exact div_le_control h he ⟨inv_ne_zero hx,by rwa [point_of_ne hx]⟩
  by_cases hx : z.1 ≠ 0
  · exact hne z hz hx
  rw [not_ne_iff] at hx
  obtain ⟨γ,T,rfl,ht,hγ,_,rfl,_⟩ := exists_isMinimalPeriodParam h.1 z hz
  have h₀ (t) : γ t ≠ 0 := fun he => h.2.1 ⟨t,he⟩
  have ha := marked_rotation_zero h (zero p) (by exact one_pos) (Or.inl hz) (h₀ 0)
  have hf : ((normalField p).eval (γ 0)).1 ≠ 0 := by
    intro hf
    simp [det2,hf,hx] at ha
  have hd : HasDerivAt (fun t => (γ t).1) _ 0 := (hγ 0).fst
  obtain ⟨r,hr,h'⟩ := hasDerivAt_ne_zero_eventually_ne hd hf
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have hdiv : Continuous (fun t => (normalField p).div (γ t)) := by unfold QuadField.div; fun_prop
  refine le_of_tendsto_of_tendsto (hdiv.continuousWithinAt (s := Ioi (0:ℝ)))
    ((cont_control hc h₀ hp α w K).continuousWithinAt (s := Ioi (0:ℝ))) ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht'
  exact hne (γ t) (mem_range_self t) (by rw [← hx]; exact h' t ht')

end DH5.Chart
end
