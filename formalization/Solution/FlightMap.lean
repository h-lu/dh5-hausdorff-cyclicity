module

public import Solution.RightLeg

/-! ### The reciprocal derivative of the upper passage and its derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def step (f : ℝ → ℝ) (x : ℝ) := (deriv f x)⁻¹
def changeRate (f : ℝ → ℝ) (x : ℝ) := -dd f x*(step f x)^2

theorem step_d {f : ℝ → ℝ} {x : ℝ} (hf : C2 f x) (hn : deriv f x ≠ 0) :
    HasDerivAt (step f) (changeRate f x) x := by
  convert! hf.dd.inv hn using 1
  dsimp only [changeRate,step]; field_simp

namespace Track

theorem Shot.rate (d : Shot) (a : ℝ) {s : ℝ} (h : C2 d.τ s) :
    step (d.map a) s = velocity d.τ s ∧ changeRate (d.map a) s = tilt d.τ s := by
  have hj := d.jet a h
  have he : step (d.map a) s = velocity d.τ s := by rw [step,hj.2.1,inv_neg,velocity]
  exact ⟨he,by rw [changeRate,he,hj.2.2,neg_neg,tilt]⟩

end Track

namespace Upper
open Track

def flight (C : Orbit) (b : ℝ) (d : Shot) := d.map (W C b)
def denom (p : Params) (r : ℝ) := r^2*P p r + r*G p r

theorem denom_eq (p : Params) {s : ℝ} (hs : s ≠ 0) :
    denom p (-s⁻¹) = -f p s 0 / s^3 := by
  rw [denom,P,G,f]; field_simp; ring

theorem B_eq (p : Params) {s : ℝ} (hs : s ≠ 0) :
    B p s = G p (-s⁻¹)/denom p (-s⁻¹) := by
  rw [eq_B,g_eq _ hs,denom_eq _ hs]
  simp only [div_eq_mul_inv,mul_inv,inv_neg,inv_inv]; ring

theorem Passage.errors {p : Params} {C : Orbit} {b : ℝ} {d : Shot} (h : Passage p C b d) :
    |step (flight C b d) b / B p d.pos - 1| ≤ 1048576*error C b ∧
    |(changeRate (flight C b d) b-deriv (B p) d.pos)/B p d.pos| ≤ 17825792*error C b := by
  have hc := h.transit.smooth
  have hh := h.transit.rate
  have hj := h.transit.curvature
  rw [h.arc.initial] at hc hh hj
  rw [flight,(d.rate _ hc).1,(d.rate _ hc).2]
  exact ⟨hh,hj⟩

theorem section_right {p : Params} {C : Orbit} {b : ℝ}
    (h : marked (normalField p) 0 C) (hf : 0 < f p b (W C b)) :
    Section (normalField p) C (start (W C b)) b := by
  have hw := pos h.2 b
  refine ⟨hit h.2 _,by unfold start point; fun_prop,?_⟩
  have hd : HasDerivAt (start (W C b)) ((W C b)⁻¹ • ((-1:ℝ),(0:ℝ))) b :=
    ((hasDerivAt_id' b).neg.prodMk (hasDerivAt_const b (1:ℝ))).const_smul ((W C b)⁻¹)
  rw [flux,hd.deriv,start,eval p b hw.ne']
  dsimp [det2]
  field_simp
  simp [hf.ne']

end Upper

end DH5
end
