module

public import Solution.SaddleTotal

/-! ### A large derivative forces negative curvature in the inward coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

theorem power_exp (C : ℝ) (n : ℕ) :
    ∀ᶠ t in atTop, C*t^n ≤ Real.exp t := by
  filter_upwards [(Real.tendsto_exp_div_pow_atTop n).eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with _ hi ht
  exact (le_div_iff₀ (pow_pos ht _)).mp hi

def derivative (p : Params) (c : ℝ) (Γ : Orbit) (x y : ℝ) :=
  deriv (out p c x y) (graph p c Γ x)
def curvature (p : Params) (c : ℝ) (Γ : Orbit) (x y : ℝ) :=
  bend (out p c x y) (graph p c Γ x)

namespace Crossing
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c r : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H x y : ℝ} {z g : ℝ → ℝ} (e : Crossing l p c Γ b a H z g x y r)
include e

theorem steep
    (hj : Tendsto (fun i => Real.log (derivative (p i) (c i) (Γ i) x y)) l atTop) :
    ∃ δ > 0, ∀ᶠ i in l,
      curvature (p i) (c i) (Γ i) x y/derivative (p i) (c i) (Γ i) x y ≤
        -Real.exp (δ * Real.log (derivative (p i) (c i) (Γ i) x y)) := by
  obtain ⟨K,hK⟩ := e.window
  have hk := hK.exists.choose_spec.Kpos
  have hf : 0 < factor K := by unfold factor; positivity
  let D := K*factor K
  have hd : 0 < D := mul_pos hk hf
  have hm := e.narrow.atTop_div_const (by norm_num : (0:ℝ)<2)
  have hu := e.lr.add e.small
  rw [add_zero] at hu
  refine ⟨1/(4*D),by positivity,?_⟩
  filter_upwards [hK,e.extent x y,hj.eventually (eventually_gt_atTop (cost x y K+factor K)),
    hj.eventually (eventually_gt_atTop 0),hj.eventually (eventually_gt_atTop (2*cost x y K)),
    e.narrow.eventually (eventually_ge_atTop 1),hu.eventually_lt_const e.right,
    e.narrow.eventually (power_exp (4*A K*(1+K)) 1),
    hm.eventually (power_exp (4*(2*K+(y-x)*P K)) 2),hm.eventually (power_exp (4*Q K) 1)]
    with i hi ht hg h₀ h₁ he hv hs ha hb
  obtain ⟨j,m,h,hj',hm'⟩ := jets e.span ht
  change j y = derivative (p i) (c i) (Γ i) x y at hj'
  change m y = curvature (p i) (c i) (Γ i) x y at hm'
  rw [← hj'] at hg h₀ h₁ ⊢
  rw [← hm']
  let E := depth (cfg p c i) (curve p c Γ i) (r i)
  change 1 ≤ E at he
  change _*E^1 ≤ Real.exp E at hs
  change _*(E/2)^2 ≤ Real.exp (E/2) at ha
  change _*(E/2)^1 ≤ Real.exp (E/2) at hb
  refine (hi.negative h he hg (Real.log_pos_iff (h.pos _ (right_mem_Icc.mpr e.span.le)).le
    |>.mp h₀ |>.le) hv.le (by rwa [pow_one] at hs)
    (by change _*E^2 ≤ Real.exp (E/2); linarith only [ha])
    (by change _*E ≤ Real.exp (E/2); linarith only [hb])).trans ?_
  rw [neg_le_neg_iff,Real.exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh : Real.log (j y) ≤ cost x y K+D*E := (hi.gain h he hg).2
  change _ ≤ E/2*_
  linarith only [hh,h₁]

end Crossing

namespace Series
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} (e : Series l p c Γ b a H z k)
include e

theorem steep {x y : ℝ} (hx : x < 0) (hy : 0 < y) (hs : 0 < a-b*y+z y)
    (hk : Saddle b a H → a/b < y)
    (hj : Tendsto (fun i => Real.log (derivative (p i) (c i) (Γ i) x y)) l atTop) :
    ∃ δ > 0, ∀ᶠ i in l,
      curvature (p i) (c i) (Γ i) x y/derivative (p i) (c i) (Γ i) x y ≤
        -Real.exp (δ * Real.log (derivative (p i) (c i) (Γ i) x y)) := by
  by_cases h : Saddle b a H
  · obtain ⟨r,hr⟩ := e.crossing h (hx.trans (div_pos h.2.1 h.1)) (hk h)
    exact hr.steep hj
  obtain ⟨K,_,he⟩ := e.upper h (hx.trans hy) hs
  obtain ⟨i,hi,h₀,h₁⟩ := (he.and ((e.extent x y).and
    (hj.eventually (eventually_gt_atTop (Real.log K))))).exists
  exact (h₁.not_ge (Real.log_le_log (effect (hx.trans hy) h₀).pos hi)).elim

end Series

end DH5.Line.Core
end
