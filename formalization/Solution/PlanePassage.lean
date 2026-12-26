module

public import Solution.PlaneBend

/-! ### Recovering the physical section map and its two derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Plane

open Scalar Variation
variable {L : Law} {x T t : ℝ} {j τ : ℝ → ℝ} {X Y : Eqn} (h : Flow L j x T X Y)

structure Frame (L : Law) (X : QuadField) (Z : Scalar.ChartMap) (speed : Eqn) : Prop where
  pos : ∀ r w, 0 < speed r w
  cont : Continuous (uncurry speed)
  equation : ∀ {r w : ℝ → ℝ} {t : ℝ}, Solves L r w t →
    HasDerivAt (fun s => Z (r s) (w s)) (speed (r t) (w t) • X.eval (Z (r t) (w t))) t

variable {Z : Scalar.ChartMap} {σ : Eqn} {P : QuadField} {r w : ℝ → ℝ}

include h in
theorem Flow.route (hf : Frame L P Z σ) (ht : 0 < T) (ha : Arrive X T x τ) :
    Route P (fun z => Z z (j z)) (Z (X T x)) x (terminal Y τ) := by
  have hs (t) (hi : t ∈ uIcc 0 T) : ContinuousAt
      (fun p : Point => (X p.2 p.1,Y p.2 p.1)) (x,t) := by
    rw [uIcc_of_le ht.le] at hi
    exact ((h.smooth _ hi).1.continuousAt.prodMk (h.smooth _ hi).2.continuousAt).comp
      (x := (x,t)) (f := fun p : Point => (p.2,p.1)) (continuousAt_snd.prodMk continuousAt_fst)
  have hm (t) (hi : t ∈ uIcc 0 T) : ContinuousAt
      (fun p : Point => (τ p.1-0)*σ (X p.2 p.1) (Y p.2 p.1)) (x,t) :=
    ((ha.1.continuousAt.comp continuousAt_fst).sub continuousAt_const).mul
      (hf.cont.continuousAt.comp (hs _ hi))
  have hc : ContinuousOn (fun t => (τ x-0)*σ (X t x) (Y t x)) (uIcc 0 T) := by
    intro t hi
    exact ((hm t hi).comp (x := t) (f := fun r => (x,r))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  have hn : ∀ᶠ z in 𝓝 x, ∀ s ∈ uIcc 0 (τ z),
      Solves L (fun r => X r z) (fun r => Y r z) s ∧
      (τ z-0)*σ (X s z) (Y s z) ∈ Ioo 0 (K+1) := by
    apply compact_moving (u := fun _ => 0) continuousAt_const ha.1.continuousAt
    rw [ha.2.1]
    intro t hi
    have hu : (τ x-0)*σ (X t x) (Y t x) < K+1 :=
      ((le_abs_self _).trans (hK t hi)).trans_lt (lt_add_one _)
    have hp : 0 < (τ x-0)*σ (X t x) (Y t x) := by
      rw [ha.2.1,sub_zero]; exact mul_pos ht (hf.pos _ _)
    have hv : Tendsto (fun p : Point => (p.2,p.1)) (𝓝 (x,t)) (𝓝 (t,x)) :=
      continuousAt_snd.prodMk_nhds continuousAt_fst
    exact (hv.eventually (h.ode _ (by rwa [uIcc_of_le ht.le] at hi))).and
      ((hm _ hi).eventually (eventually_mem_set.mpr (Ioo_mem_nhds hp hu)))
  refine ⟨h.terminal_smooth ht ha,K+1,?_⟩
  filter_upwards [hn,h.start,ha.2.2] with z hz hz₀ hz₁
  have hσ : ContinuousOn (fun t => σ (X t z) (Y t z)) (uIcc 0 (τ z)) := by
    intro t hi
    obtain ⟨h₁,h₂⟩ := (hz t hi).1
    exact (hf.cont.continuousAt.comp (h₁.continuousAt.prodMk h₂.continuousAt)).continuousWithinAt
  have hh := travel_clock (A := fun t => Z (X t z) (Y t z)) hσ (fun t hi => (hz t hi).2.1)
    (fun t hi => (hz t hi).2.2.le) (fun t hi => hf.equation (hz t hi).1)
  rwa [hz₀.1,hz₀.2,hz₁] at hh

structure Response (L : Law) (T : ℝ) (r w a b v : ℝ → ℝ) : Prop where
  x : ∀ t ∈ Icc 0 T, HasDerivAt a
    (L.fx (r t) (w t)*a t+L.fy (r t) (w t)*b t) t
  y : ∀ t ∈ Icc 0 T, HasDerivAt b
    (L.gx (r t) (w t)*a t+L.gy (r t) (w t)*b t) t
  curve : ∀ t ∈ Icc 0 T, HasDerivAt v
    (L.hx (r t) (w t)*a t+L.hy (r t) (w t)*b t) t

structure Result (L : Law) (T : ℝ) (j r w a b v f : ℝ → ℝ) : Prop
    extends Response L T r w a b v where
  x₀ : a 0 = 1
  y₀ : b 0 = deriv j (r 0)
  v₀ : v 0 = deriv (initial L j) (r 0)/initial L j (r 0)
  endpoint : f (r 0) = w T
  variation : ∀ t ∈ Icc 0 T,
    L.f (r t) (w t)*b t - L.g (r t) (w t)*a t =
      Real.exp (∫ s in (0:ℝ)..t, L.trace (r s) (w s))*initial L j (r 0)
  first : deriv f (r 0)*L.f (r T) (w T) =
      L.f (r T) (w T)*b T - L.g (r T) (w T)*a T
  second : bend f (r 0) + L.fy (r T) (w T)*deriv f (r 0)/L.f (r T) (w T) =
      L.trace (r T) (w T)*(-a T/L.f (r T) (w T)) + v T

end DH5.Plane
end
