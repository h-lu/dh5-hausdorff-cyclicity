module

public import Solution.PlaneJac
public import Solution.Effects

/-! ### The terminal curvature from the determinant and the transverse flux -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Plane

open Scalar Variation
variable {L : Law} {x T t : ℝ} {j τ : ℝ → ℝ} {X Y : Eqn} (h : Flow L j x T X Y)

def initial (L : Law) (j : ℝ → ℝ) (z : ℝ) := L.f z (j z)*deriv j z - L.g z (j z)

namespace Flow
include h

theorem start_det :
    det L X Y 0 =ᶠ[𝓝 x] initial L j := by
  have hx : X 0 =ᶠ[𝓝 x] fun z => z := h.start.mono fun _ he => he.1
  have hy : Y 0 =ᶠ[𝓝 x] j := h.start.mono fun _ he => he.2
  filter_upwards [hx.eventually_nhds,hy.eventually_nhds] with z ha hb
  change X 0 =ᶠ[𝓝 z] (fun z => z) at ha
  change Y 0 =ᶠ[𝓝 z] j at hb
  rw [det,V,V,hb.deriv_eq,ha.deriv_eq,ha.eq_of_nhds,hb.eq_of_nhds,
    (hasDerivAt_id' z).deriv,mul_one,initial]

theorem transport (hf : Smooth L) (hi : t ∈ Icc 0 T) :
    det L X Y t x = Real.exp (∫ r in (0:ℝ)..t, L.trace (X r x) (Y r x))*initial L j x := by
  have hs : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le hi.1]
    exact Icc_subset_Icc le_rfl hi.2
  have he : ContinuousOn (fun r => L.trace (X r x) (Y r x)) (uIcc 0 t) := by
    intro r hr
    exact (hf.dh (h.sol (hs hr)).1 (h.sol (hs hr)).2).continuousAt.continuousWithinAt
  rw [← (h.start_det).eq_of_nhds]
  exact linear_eq (v := fun s => det L X Y s x) he (fun _ hr =>
    (det_step hf (h.smooth _ (hs hr)).1 (h.smooth _ (hs hr)).2 (h.at_time (hs hr))).2.2)

theorem start_log (hf : Smooth L) (ht : 0 < T) (hn : initial L j x ≠ 0) :
    V (logDet L X Y) 0 x = deriv (initial L j) x/initial L j x := by
  have hv := h.start_det
  have hd := h.smooth_det hf (left_mem_Icc.mpr ht.le)
  have he := (Variation.dx (hd.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hl := (he.log (hv.eq_of_nhds.trans_ne hn)).deriv
  rw [hv.deriv_eq,hv.eq_of_nhds] at hl
  exact hl

theorem end_log (hf : Smooth L) (ht : 0 < T) (ha : Arrive X T x τ)
    (hn : det L X Y T x ≠ 0) (he : L.f (X T x) (Y T x) ≠ 0) :
    bend (terminal Y τ) x + L.fy (X T x) (Y T x)*deriv (terminal Y τ) x/L.f (X T x) (Y T x) =
      L.trace (X T x) (Y T x)*deriv τ x + V (logDet L X Y) T x := by
  have hi := right_mem_Icc.mpr ht.le
  have hj := h.terminal_smooth ht ha
  have hh := (h.first ht ha).2
  have hm : deriv (terminal Y τ) x ≠ 0 := left_ne_zero_of_mul (hh.trans_ne hn)
  have hp := (h.smooth_det hf hi).log hn
  have hs := (h.log_step hf hi hn).1
  have hρ : ContDiffAt ℝ 2 (uncurry (logDet L X Y)) (τ x,x) := by
    rw [ha.2.1]; exact hp
  have ht' : HasDerivAt (fun s => logDet L X Y s x)
      (L.trace (X T x) (Y T x)) (τ x) := by rw [ha.2.1]; exact hs
  have hl := along_graph (hρ.differentiableAt (by norm_num)) ha.1.d ht'
  rw [ha.2.1] at hl
  have hg := hf.df (hasDerivAt_const x (X T x)) hj.d
  have hx : terminal Y τ x = Y T x := by rw [terminal,ha.2.1]
  have hk := (hj.dd.mul hg).log (mul_ne_zero hm (show L.f (X T x) (terminal Y τ x) ≠ 0 by
    rw [hx]; exact he))
  have h₁ := (hk.congr_of_eventuallyEq (f₁ := fun z => logDet L X Y (τ z) z) (by
    filter_upwards [h.derivatives ht ha,ha.2.2] with z hz hz'
    rw [logDet,← hz.2,hz']; rfl)).unique hl
  dsimp only [Pi.mul_apply] at h₁
  rw [hx,mul_zero,zero_add] at h₁
  rw [← h₁,bend]
  field_simp

end Flow

end DH5.Plane
end
