module

public import Solution.ScalarLink

/-! ### The outward scalar equation with logarithmic abscissa as time -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

def F (q : Data) (r w : ℝ) := (w-Lane.H q r)/V q r w - l r*w
def G (q : Data) (r w : ℝ) := (1-Vw q r w*((w-Lane.H q r)/V q r w))/V q r w - l r
def G₂ (q : Data) (r w : ℝ) :=
  -2*(Lane.R q r*((w-Lane.H q r)/V q r w) + Vw q r w*(G q r w+l r))/V q r w
def rate (q : Data) (r w : ℝ) := v r/V q r w
def region (q : Data) := {a : Point | 0 < V q a.1 a.2}

variable {q : Data} {p : Params} {r w c : ℝ}

theorem Vcont (q : Data) : Continuous (uncurry (V q)) := (smooth q).fst.continuous.neg |>.congr
  (by intro a; simp [law,uncurry])

theorem Vw_d (q : Data) (r w : ℝ) : HasDerivAt (V q r) (Vw q r w) w := by
  have hd := hasDerivAt_id' w
  convert! ((hd.const_mul (Q q r)).const_add (Lane.P q r)).add ((hd.fun_pow 2).const_mul (Lane.R q r))
    using 1
  unfold Vw; ring

theorem F_d (hv : 0 < V q r w) : HasDerivAt (F q r) (G q r w) w := by
  have hd := hasDerivAt_id' w
  convert! (((hd.sub_const _).div (Vw_d q r w) hv.ne').sub (hd.const_mul (l r))) using 1
  unfold G
  field_simp

theorem G_d (hv : 0 < V q r w) : HasDerivAt (G q r) (G₂ q r w) w := by
  have hd := hasDerivAt_id' w
  have hh : HasDerivAt (Vw q r) (2*Lane.R q r) w := by
    simpa only [mul_one] using! (hd.const_mul (2*Lane.R q r)).const_add (Q q r)
  convert! ((((hh.mul ((hd.sub_const (Lane.H q r)).div (Vw_d q r w) hv.ne')).const_sub 1).div
    (Vw_d q r w) hv.ne').sub_const (l r)) using 1
  simp only [G₂,G,Pi.mul_apply,Pi.div_apply]
  field_simp; ring

theorem regular (q : Data) :
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (F q)) (region q) := by
  have hm := m_smooth
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := by unfold v; fun_prop
  apply ContDiffOn.sub
  · apply ContDiffOn.div _ _ (fun a h => (show 0 < V q a.1 a.2 from h).ne')
    · unfold Lane.H; fun_prop
    unfold V Lane.P Q Lane.R; fun_prop
  unfold Lane.l; fun_prop

theorem frame (gs : GSimple p c) : Scalar.Frame (normalField p) (F (coeff p c 1))
    (rate (coeff p c 1)) (point p c 1) (region (coeff p c 1)) := by
  let q := coeff p c 1
  refine ⟨isOpen_lt continuous_const (Vcont _),?_,?_⟩
  · exact ContinuousOn.div (show ContinuousOn (fun a : Point => v a.1) _ by unfold v; fun_prop)
      (Vcont _).continuousOn (fun a h => (show 0 < V q a.1 a.2 from h).ne')
  intro u t ht hd
  have hv : 0 < V q t (u t) := ht
  have hh := horiz gs (show (1:ℝ)^2 = 1 by norm_num) t (u t)
  have hp := vp t
  apply physical (u := fun t => 1*Real.exp t) (v := fun t => ρ t*u t) gs.2.2.2.2.ne'
  · convert (Real.hasDerivAt_exp t).const_mul 1 using 1
    rw [← point,rate]
    change v t/V q t (u t)*_ = _
    field_simp
    change _ = V q t (u t) at hh
    rw [← hh]
    linear_combination -v t*dx p c (point p c 1 t (u t))*ev t
  convert! (ρ_d t).mul hd using 1
  rw [← point,Lane.normal gs,rate,F]
  change v t/V q t (u t)*_ = _+ρ t*((u t-Lane.H q t)/V q t (u t)-_)
  field_simp
  have he : ρ t*Lane.H q t = -h p c*v t := by simpa [q] using height p c 1 t
  linear_combination he + ρ t*u t*ev t

theorem reverse {X : QuadField} {F σ : Scalar.Eqn} {Z : Scalar.ChartMap} {U : Set Point}
    (he : Scalar.Frame X F σ Z U) :
    Scalar.Frame ((-1:ℝ) • X) F (fun t s => -σ t s) Z U := by
  refine ⟨he.opened,he.rate.neg,?_⟩
  intro u t ht hd
  rw [QuadField.eval_smul,smul_smul,mul_neg_one,neg_neg]
  exact he.equation ht hd

end DH5.Line.Outward
end
