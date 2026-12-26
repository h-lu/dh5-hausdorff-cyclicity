module

public import Solution.Reference

/-! ### Normal displacement on the two vertical charts -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

def N (p : Params) (c t : ℝ) := E p c*(1+c*t)-D p c*t
def R (p : Params) (c t w : ℝ) := N p c t / Upper.f p t w - 1
def Y (p : Params) (c t w : ℝ) := t^2/(c*Upper.f p t w)

variable {p : Params} {c s u : ℝ}

theorem vertical (p : Params) (c : ℝ) (s u : ℝ) :
    (1+c*s)*Upper.f p s u+c*Upper.D p s u =
      M p c*(-s)*u+(1+p.ε^2*c)*(1+c*s)*u+G p c*s^2+N p c s*(1+c*s) := by
  unfold Upper.f Upper.D N
  rw [D_eq]
  unfold Bottom.g M E G
  ring

theorem vertical_J (h : LSimple p c) (s u : ℝ) :
    J p c*c*Upper.D p s u+low p c s*Upper.f p s u =
      N p c s*(u+low p c s)+J p c*G p c*s^2 := by
  have hh : J p c*M p c = D p c := div_mul_cancel₀ _ (Chart.M_pos _ _).ne'
  have he := vertical p c s u
  unfold low N at *
  linear_combination J p c*he + (-s*u)*hh + ((1+c*s)*u)*intercept h

theorem bottom (h : LSimple p c) {t w : ℝ} (hw : 0 < w)
    (hd : 0 < Bottom.speed p t w) :
    Bottom.F p t w-J p c*c =
      ((Bottom.f p t w - N p c t)*(w-low p c t)+J p c*G p c*t^2)/
        (w*Bottom.speed p t w) := by
  have he := vertical_J h t (-w)
  rw [show Upper.f p t (-w) = Bottom.f p t w by unfold Upper.f Bottom.f; ring,
    show Upper.D p t (-w) = -w*Bottom.speed p t w by
      unfold Upper.D Bottom.speed; field_simp; ring] at he
  rw [Bottom.F]; field_simp
  linear_combination he

theorem top (h : LSimple p c) (hc : 0 < c) (hf : Upper.f p s u ≠ 0) :
    Upper.D p s u/Upper.f p s u-u/(c*J p c) =
      R p c s u*(s-high p c u)+G p c*Y p c s u := by
  have hj := J_pos h
  have hh := vertical_J h s u
  unfold low at hh
  rw [R,high,Y]
  field_simp
  linear_combination hh

theorem top_zero (h : LSimple p c) (hc : 0 < c) (hf : Upper.f p s 0 ≠ 0) :
    Upper.B p s = R p c s 0*(s-high p c 0)+G p c*Y p c s 0 := by
  simpa only [zero_div,sub_zero] using! top h hc hf

theorem upper_ode (h : LSimple p c) (hc : 0 < c) {a t : ℝ} {x : ℝ → ℝ}
    (hf : Upper.f p (x t) (Upper.height a t) ≠ 0)
    (hx : HasDerivAt x (Upper.A p a t (x t)) t) :
    HasDerivAt (fun z => x z-high p c (Upper.height a z))
      (R p c (x t) (Upper.height a t)*(x t-high p c (Upper.height a t))+
        G p c*Y p c (x t) (Upper.height a t)) t := by
  rw [← top h hc hf]
  convert! hx.sub ((((((hasDerivAt_id' t).neg.exp.const_mul a).div_const (J p c)).const_add 1).neg).div_const c)
    using 1
  simp only [Upper.A,Upper.height,Pi.neg_apply]
  ring

end DH5.Guide
end
