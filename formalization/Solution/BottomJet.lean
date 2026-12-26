module

public import Solution.BottomTransfer

/-! ### Uniform first and second derivative estimates at all admissible inputs -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem inc_of_deriv {a b : ℝ} {u f : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt u (f t) t)
    (hp : ∀ t ∈ uIcc a b, 0 ≤ f t) : u a ≤ u b := by
  have hm : MonotoneOn u (uIcc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f) (convex_Icc _ _)
      (fun _ ht => (hd _ ht).continuousAt.continuousWithinAt)
      (fun _ ht => (hd _ (interior_subset ht)).hasDerivWithinAt)
      (fun _ ht => hp _ (interior_subset ht))
  exact hm left_mem_uIcc right_mem_uIcc hab

namespace Bottom
open intervalIntegral Variation

variable {p : Params} {x t w : ℝ} {φ : Scalar.Eqn}

theorem FWW_bounds (h : Box p t w) (hp : Gate p) (ht : t ∈ Icc (-a) a) :
    0 ≤ FWW p t w*speed p t w^2 ∧ FWW p t w*speed p t w^2 ≤ 48*size p := by
  obtain ⟨hg,hl,hq,hq',_⟩ := h.speeds hp ht
  obtain ⟨_,h₁,h₂⟩ := h.relative hp ht
  have hs := (fast_bound hp ht h.pos).trans (by norm_num : (1:ℝ)/128 ≤ 1)
  have hd := h.speed hp ht
  have hv := h.rate hp ht
  have hb := mul_le_mul (neg_le_neg h₁) hl hg.le (by norm_num)
  have hc := mul_le_mul (mul_le_mul hv.2 hs hd.le (by norm_num)) hq' hq.le (by norm_num)
  have hm : 0 < -(FW p t w*speed p t w) := by linarith only [h₂]
  rw [FWW,show -2*g p t/w^3 = -2*(g p t/w^3) by ring,
    sq (speed p t w),← mul_assoc,div_mul_cancel₀ _ hd.ne']
  constructor
  · linarith only [mul_pos hm hg,mul_nonneg (mul_nonneg hv.1 hd.le) hq.le]
  linarith only [hb,hc]

namespace Crossing

variable (h : Crossing p x φ) (hp : Gate p)
include h hp

theorem fast (ht : t ∈ uIcc (-a) a) : 0 < speed p t (φ t x) :=
  (h.box _ ht).speed hp (interval ▸ ht)

theorem partials : Scalar.Partials (F p) (FW p) (FWW p) (-a) a x φ := by
  constructor
  · intro t ht
    have hw := (h.box _ ht).pos
    have hh := (speed_deriv p t hw).continuousAt.tendsto
    filter_upwards [eventually_gt_nhds hw,hh.eventually_const_lt (h.fast hp ht)]
      with z hz hs
    exact F_deriv hz hs
  exact fun _ ht => FW_deriv (h.box _ ht).pos (h.fast hp ht)

theorem cont : ContinuousOn (fun r => FW p r (φ r x)) (uIcc (-a) a) := by
  intro t ht
  have hw := (h.box _ ht).pos
  have hs := h.fast hp ht
  have hc := (h.solution ht).continuousAt
  have hh : ContinuousAt (fun r => speed p r (φ r x)) t :=
    (drift_deriv (w := fun r => φ r x) hw (h.solution ht)).continuousAt
  have hf : ContinuousAt (fun r => F p r (φ r x)) t :=
    (F_smooth (z := (t,φ t x)) hw hs).continuousAt.comp (x := t)
      (f := fun r => (r,φ r x)) (continuousAt_id.prodMk hc)
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.div _ hh hs.ne'
  have hn := pow_ne_zero 2 hw.ne'
  unfold g; fun_prop

theorem pos (ht : t ∈ uIcc (-a) a) : 0 < V φ t x :=
  h.d_pos (h.partials hp) (h.cont hp) ht

theorem upper : V φ a x ≤ Real.exp (2/a)*Real.exp (-Real.pi/p.ε) := by
  rw [h.d_eq (h.partials hp) (h.cont hp) right_mem_uIcc,← Real.exp_add,Real.exp_le_exp,
    neg_div,← sub_eq_add_neg]
  refine (integral_mono_on ordered (h.cont hp).intervalIntegrable
    ((rate_cont hp.eps).intervalIntegrable _ _) ?_).trans (rate_bound hp.eps a_pos)
  intro t ht
  have ht' : t ∈ uIcc (-a) a := interval.symm ▸ ht
  have hb := h.box _ ht'
  exact FW_bound hb.pos (h.fast hp ht') (ht.2.trans (by norm_num [a]))
    (hp.gpos t ht).le (hb.rate hp ht).1

def ratio (φ : Scalar.Eqn) (x t : ℝ) := V (V φ) t x / V φ t x

def weight (p : Params) (φ : Scalar.Eqn) (x t : ℝ) := V φ t x / speed p t (φ t x)

def cost (p : Params) (φ : Scalar.Eqn) (x t : ℝ) :=
  V φ t x * (drift p t (φ t x) - FW p t (φ t x)*speed p t (φ t x)) / speed p t (φ t x)^2

theorem ratio_d (ht : t ∈ uIcc (-a) a) :
    HasDerivAt (ratio φ x) (FWW p t (φ t x)*V φ t x) t := by
  have hv := h.pos hp ht
  convert! (h.dd_ode (h.partials hp) ht).div (h.d_ode (h.partials hp) ht) hv.ne' using 1
  field_simp; ring

theorem weight_d (ht : t ∈ uIcc (-a) a) :
    HasDerivAt (weight p φ x) (-cost p φ x t) t := by
  convert! (h.d_ode (h.partials hp) ht).div (drift_deriv (h.box _ ht).pos (h.solution ht))
    (h.fast hp ht).ne' using 1
  unfold cost; ring

theorem bound (ht : t ∈ uIcc (-a) a) :
    0 ≤ FWW p t (φ t x)*V φ t x ∧ FWW p t (φ t x)*V φ t x ≤ 96*size p*cost p φ x t := by
  have hv := h.pos hp ht
  have hs := h.fast hp ht
  have hb := h.box _ ht
  have ht' : t ∈ Icc (-a) a := interval ▸ ht
  obtain ⟨hd,_,hw⟩ := hb.relative hp ht'
  obtain ⟨hn,hb⟩ := FWW_bounds hb hp ht'
  refine ⟨mul_nonneg (nonneg_of_mul_nonneg_left hn (sq_pos_of_pos hs)) hv.le,?_⟩
  rw [cost,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hr : 1/2 ≤ drift p t (φ t x)-FW p t (φ t x)*speed p t (φ t x) := by
    linarith only [hw,(abs_le.mp hd).1]
  linarith only [mul_le_mul_of_nonneg_left hb hv.le,
    mul_le_mul_of_nonneg_left hr (mul_nonneg (size_nonneg p) hv.le)]

theorem distortion (hx : x ∈ inputs) :
    0 ≤ ratio φ x a ∧ ratio φ x a ≤ (96*(2/a^2))*size p := by
  have h₀ : ratio φ x (-a) = 0 := by rw [ratio,h.dd_start,zero_div]
  have h₁ : weight p φ x (-a) ≤ 2/a^2 := by
    have hs := h.fast hp left_mem_uIcc
    rw [h.same] at hs
    rw [weight,h.same,h.d_start,div_le_div_iff₀ hs (sq_pos_of_pos a_pos)]
    linarith only [(start hp hx).2]
  have h₂ : 0 ≤ weight p φ x a :=
    (div_pos (h.pos hp right_mem_uIcc) (h.fast hp right_mem_uIcc)).le
  have h₃ := size_nonneg p
  constructor
  · rw [← h₀]
    exact inc_of_deriv ordered (fun _ ht => h.ratio_d hp ht) (fun _ ht => (h.bound hp ht).1)
  have hi := inc_of_deriv ordered (fun t ht =>
    (((h.weight_d hp ht).const_mul (96*size p)).add (h.ratio_d hp ht)).neg)
    (fun t ht => by linarith only [(h.bound hp ht).2])
  dsimp only [Pi.neg_apply,Pi.add_apply] at hi
  linarith only [hi,h₀,mul_le_mul_of_nonneg_left h₁ h₃,mul_nonneg h₃ h₂]

end Crossing
end Bottom
end DH5
end
