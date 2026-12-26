module

public import Solution.Projected

/-! ### A scalar energy test excluding a zero scale -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

theorem primitive_pos {f : ℝ → ℝ} (h : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => ∫ r in (1:ℝ)..u, f r) (f x) x := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable (h.mono ?_)
    intro y hy
    exact lt_of_lt_of_le (lt_min one_pos hx) hy.1
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi h x hx
  exact isOpen_Ioi.continuousOn_iff.mp h hx

theorem periodic_deriv_zero {f f' : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T)
    (hT : 0 < T) (hd : ∀ t, HasDerivAt f (f' t) t) (hn : ∀ t, 0 ≤ f' t) (t : ℝ) :
    f' t = 0 := by
  have hm := monotone_of_hasDerivAt_nonneg hd hn
  have hmax : IsLocalMax f t := by
    refine Eventually.of_forall fun s => ?_
    obtain ⟨r,hr,he⟩ := hp.exists_mem_Ioc hT s (t-T)
    rw [sub_add_cancel] at hr
    exact he.trans_le (hm hr.2)
  exact hmax.hasDerivAt_eq_zero (hd t)

namespace Line

def weight (a y : ℝ) := Real.exp (-2*a*Real.log y)

def force (p : Params) (c y : ℝ) := j p c+y*(f p c+C p c*y)

def energy (p : Params) (c x y : ℝ) :=
  weight (A p c) y*x^2/2 - ∫ r in (1:ℝ)..y, weight (A p c) r*force p c r/r

variable {p : Params} {c : ℝ} {Γ : Orbit} {γ : ℝ → Point}

theorem energy_deriv (hd : D p c ≠ 0) (hg : G p c = 0) (hh : h p c = 0) {t : ℝ}
    (hγ : HasDerivAt γ ((normalField p).eval (γ t)) t) (hy : 0 < y p c (γ t)) :
    HasDerivAt (fun s => energy p c (x p c (γ s)) (y p c (γ s)))
      (weight (A p c) (y p c (γ t))*(x p c (γ t))^2*(d p c+B p c*y p c (γ t))) t := by
  have hc : ContinuousOn (fun r => weight (A p c) r*force p c r/r) (Ioi 0) := by
    apply isOpen_Ioi.continuousOn_iff.mpr
    intro r hr
    have h : r ≠ 0 := (show 0 < r from hr).ne'
    unfold weight force; fun_prop
  obtain ⟨hx',hy'⟩ := deriv_linear (c := c) hγ
  rw [dy_eq hd,hg,hh,mul_zero,zero_mul,add_zero,add_zero] at hy'
  rw [dx_eq hd hg] at hx'
  have hw : HasDerivAt (fun r => weight (A p c) (y p c (γ r)))
      (weight (A p c) (y p c (γ t))*(-2*A p c*x p c (γ t))) t := by
    convert! ((hy'.log hy.ne').const_mul (-2*A p c)).exp using 1
    unfold weight; field_simp
  convert! (((hw.mul (hx'.fun_pow 2)).div_const 2).sub ((primitive_pos hc hy).comp t hy')) using 1
  unfold force
  field_simp
  ring

theorem neg_d (hc : marked (normalField p) 0 Γ) (hd : D p c ≠ 0) (hg : G p c = 0)
    (hb : 0 < B p c) (hh : h p c = 0) : d p c < 0 := by
  by_contra! h₀
  obtain ⟨γ,T,hT,hγ,ht,rfl,_⟩ := hc.1
  obtain ⟨r,hr,t,he⟩ := ray_hit hc.2 (v := (1,c)) (by simp)
  have hx : x p c (γ t) ≠ 0 := by
    rw [he,x,hh]
    simp [Z,mul_comm,hd,hr.ne']
  have hy (s) := barrier hc hd (Or.inl hg) (mem_range_self s)
  have hp : Function.Periodic (fun s => energy p c (x p c (γ s)) (y p c (γ s))) T :=
    fun s => by simp only [ht]
  have hw (s) : 0 < weight (A p c) (y p c (γ s)) := Real.exp_pos _
  have hf (s) := add_pos_of_nonneg_of_pos h₀ (mul_pos hb (hy s))
  have hz := periodic_deriv_zero hp hT (fun s => energy_deriv hd hg hh (hγ s) (hy s))
    (fun s => mul_nonneg (mul_nonneg (hw s).le (sq_nonneg _)) (hf s).le) t
  exact (mul_pos (mul_pos (hw t) (sq_pos_of_ne_zero hx)) (hf t)).ne' hz

theorem cube_pos (hc : marked (normalField p) 0 Γ) (hd : D p c ≠ 0) (hg : G p c = 0)
    (hb : 0 < B p c) : 0 < scaleCube p c := by
  rw [cube hd hg]
  by_cases hh : h p c = 0
  · exact lt_max_of_lt_left (pow_pos (abs_pos.mpr (neg_d hc hd hg hb hh).ne) 3)
  exact lt_max_of_lt_right (lt_max_of_lt_right (abs_pos.mpr hh))

end Line
end DH5
end
