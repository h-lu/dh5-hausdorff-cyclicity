module

public import Solution.SpeedGap

/-! ### Exact derivatives of the two projected speeds -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart

def P' (p : Params) (r : ℝ) := 1-2*p.δ*r

theorem P_deriv (p : Params) (r : ℝ) : HasDerivAt (P p) (P' p r) r := by
  have hh := hasDerivAt_id' r
  convert! hh.sub ((hh.pow 2).const_mul p.δ) using 1
  unfold P'; ring

def Q' (p : Params) (r : ℝ) :=
  2*r*P p r + r^2*P' p r + G p r + r*gp p r

theorem Q_deriv (p : Params) (r : ℝ) :
    HasDerivAt (Upper.denom p) (Q' p r) r := by
  have hh := hasDerivAt_id' r
  convert! (((hh.pow 2).mul (P_deriv p r)).add (hh.mul (Exterior.G_deriv p r))) using 1
  simp only [Q',Pi.pow_apply]; ring

def correction (p : Params) (r : ℝ) :=
  gp p r*r/(P p r*Upper.denom p r) + r^2*Q' p r/(Upper.denom p r)^2

variable {p : Params} {x : ℝ}

theorem upper_deriv (hx : x ≠ 0) (hp : 0 < P p (-x⁻¹)) (hd : 0 < Upper.denom p (-x⁻¹)) :
    deriv (Upper.B p) x = gp p (-x⁻¹) / P p (-x⁻¹) - G p (-x⁻¹)*correction p (-x⁻¹) := by
  have hs : HasDerivAt (fun y : ℝ => -y⁻¹) ((-x⁻¹)^2) x := by
    convert! ((hasDerivAt_id' x).inv hx).neg using 1
    field_simp
  have he : Upper.B p =ᶠ[𝓝 x] fun y => G p (-y⁻¹)/Upper.denom p (-y⁻¹) :=
    (eventually_ne_nhds hx).mono fun _ hi => Upper.B_eq _ hi
  rw [he.deriv_eq]
  refine (((Exterior.G_deriv p _).comp x hs).fun_div
    ((Q_deriv p _).comp x hs) hd.ne').deriv.trans ?_
  simp only [comp_apply,correction]
  generalize -x⁻¹ = r at hp hd ⊢
  field_simp
  unfold Upper.denom; ring

theorem left_deriv (hp : 0 < P p (Real.exp x)) :
    deriv (Left.B p) x = gp p (Real.exp x)/P p (Real.exp x) -
      (1+Real.exp x*P' p (Real.exp x)/P p (Real.exp x))*Left.B p x := by
  have hs := Real.hasDerivAt_exp x
  have hx := Real.exp_pos x
  have hh := ((Exterior.G_deriv p _).comp x hs).fun_div
    (hs.mul ((P_deriv p _).comp x hs)) (mul_pos hx hp).ne'
  refine hh.deriv.trans ?_
  simp only [Pi.mul_apply,comp_apply,Left.B]
  field_simp

theorem Joined.left_deriv_bound {C : Orbit} {u : Cuts} (e : Joined p C u) :
    deriv (Left.B p) u.out.pos ≤ gp p u.l/P p u.l - 2*Left.B p u.out.pos := by
  have hh : u.l*P' p u.l / P p u.l ≤ 1 := by
    rw [div_le_iff₀ e.P_pos,one_mul,P,P']
    linarith only [mul_nonneg e.outlet.field.delta.le (sq_nonneg u.l)]
  rw [left_deriv e.P_pos]
  change gp p u.l / P p u.l - (1+u.l*P' p u.l/P p u.l) * _ ≤ _
  linarith only [mul_le_mul_of_nonpos_right hh e.negative.le]

theorem correction_lim {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts} (h : Series p C u) :
    Tendsto (fun i => correction (p i) (u i).r) atTop (𝓝 3) := by
  have hf : ContinuousAt (fun z : Upper.Pack × ℝ => correction (Upper.unpack z.1) z.2) (0,1) := by
    simp only [correction,Upper.unpack,Upper.denom,Q',P',P,gp,G]
    fun_prop (disch := norm_num)
  have hh := hf.tendsto.comp ((Upper.pack_limit h.data.bad.toSequence).prodMk_nhds h.data.slope)
  convert! hh using 2
  norm_num [correction,Upper.unpack,Upper.denom,Q',P',P,gp,G]

end DH5.Infinity
end
