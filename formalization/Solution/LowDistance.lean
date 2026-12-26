module

public import Solution.LowPass

/-! ### An exponential lower bound and uniform stability for the finite contraction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law.LowZone

variable {L : Law} {κ δ M ε r t x y : ℝ} {q : Param} {u v : ℝ → ℝ}
    (h : L.LowZone κ δ M ε q)
include h

theorem lower (ht : t ≤ δ) (hu : L.LowPath δ q (-t) t x u)
    (hv : L.LowPath δ q (-t) t y v) (hx : x ≤ y) :
    (y-x)*Real.exp (-(κ*Real.pi)/ε) ≤ v t-u t := by
  let g := fun s => -κ*time ε s
  let f := fun s => -(1/2)*time ε s
  have hp : 0 < κ := one_pos.trans h.rate
  have he : (v (-t)-u (-t))*Real.exp (g t-g (-t)) ≤ v t-u t ∧
      v t-u t ≤ (v (-t)-u (-t))*Real.exp (f t-f (-t)) := by
    apply growth (u := v-u) hu.order
    · rw [Pi.sub_apply,hv.start,hu.start]; exact sub_nonneg.mpr hx
    intro s hs
    obtain ⟨α,hα,ha⟩ := h.secant ((abs_le.mpr hs).trans ht) (hu.range _ hs) (hv.range _ hs)
    refine ⟨α,_,_,?_,(time_d h.pos s).const_mul (-κ),(time_d h.pos s).const_mul (-(1/2:ℝ)),?_,?_⟩
    · rw [Pi.sub_apply,← ha]
      exact (hv.ode hs).sub (hu.ode hs)
    · simpa only [← mul_div_assoc,mul_one] using hα.1
    simpa only [← mul_div_assoc,mul_one] using hα.2
  rw [hu.start,hv.start] at he
  refine le_trans ?_ he.1
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx)
  rw [Real.exp_le_exp]
  unfold g
  have hs := mul_le_mul_of_nonneg_left (time_span h.pos t) hp.le
  rw [← mul_div_assoc] at hs
  rw [neg_div]
  linarith only [hs]

theorem varying (ht : t ≤ δ) (hu : L.LowPath δ q (-t) t x u)
    (hv : L.LowPath δ (q.1,q.2.1,0) (-t) t y v) :
    |u t-v t| ≤ |x-y|+2*(M*|q.2.2|) := by
  have hp := h.positive
  have he : |u t-v t| ≤ |u (-t)-v (-t)| * drop ε (-t) t + 2*(M*|q.2.2|) := by
    apply low_control (u := u-v) h.pos hu.order (by positivity)
    intro s hs
    have hs' := (abs_le.mpr hs).trans ht
    obtain ⟨α,hα,ha⟩ := h.secant hs' (hv.range _ hs) (hu.range _ hs)
    refine ⟨α,_,?_,hα.2,h.tilt hs' (hv.range _ hs)⟩
    convert! (hu.ode hs).sub (hv.ode hs) using 1
    rw [Pi.sub_apply,← ha]
    ring
  rw [hu.start,hv.start] at he
  exact he.trans (add_le_add_left (mul_le_of_le_one_right (abs_nonneg _)
    (drop_le h.pos hu.order)) _)

end DH5.Three.Law.LowZone
end
