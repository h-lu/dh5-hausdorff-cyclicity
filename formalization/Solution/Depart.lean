module

public import Solution.SharpGain

/-! ### Starting on a graph at variable time and leaving at a fixed time -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

open Variation

structure Depart (φ : Eqn) (T x : ℝ) (j z : ℝ → ℝ) : Prop where
  signal : C2 j T
  smooth : C2 z T
  end_eq : z T = x
  match_eq : ∀ᶠ t in 𝓝 T, φ t (z t) = j t

variable {F G H φ : Eqn} {a T x : ℝ} {j z : ℝ → ℝ}

theorem along_input {t v w : ℝ}
    (hc : DifferentiableAt ℝ (uncurry φ) (t,z t)) (ht : HasDerivAt z v t)
    (hp : HasDerivAt (fun s => φ s (z t)) w t) :
    HasDerivAt (fun s => φ s (z s)) (w+V φ t (z t)*v) t := by
  have he := (dt hc).unique hp
  have hh := (dx hc).deriv
  convert! hc.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,z s)) t ((hasDerivAt_id' t).prodMk ht)
    using 1
  rw [show ((1:ℝ),v) = ((1:ℝ),(0:ℝ)) + v • ((0:ℝ),(1:ℝ)) by ext <;> simp,
    map_add,map_smul,he,smul_eq_mul,mul_comm v]
  exact congrArg (fun u => w+u*v) hh

theorem Visit.depart (h : Visit F a T x φ) (hj : C2 j T) (he : φ T x = j T)
    (hn : V φ T x ≠ 0) : ∃ z, Depart φ T x j z := by
  let R := fun p : Point => φ p.1 p.2 - j p.1
  have hc : ContDiffAt ℝ 2 R (T,x) :=
    ((h.smooth _ right_mem_uIcc).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).sub
      (hj.comp _ contDiffAt_fst)
  obtain ⟨z,h₀,hz,hh,_⟩ := implicit_scalar hc (by norm_num) (sub_eq_zero.mpr he)
    ((h.d right_mem_uIcc).sub_const (j T)) hn
  exact ⟨z,hj,hz,h₀,hh.mono fun _ hi => sub_eq_zero.mp hi⟩

namespace Depart
variable (h : Visit F a T x φ) (hz : Depart φ T x j z)
include h hz

theorem moving : ∀ᶠ t in 𝓝 T, V φ t (z t)*deriv z t = deriv j t-F t (j t) := by
  have hc : Tendsto (fun t => (t,z t)) (𝓝 T) (𝓝 (T,x)) := by
    rw [← hz.end_eq]; exact tendsto_id.prodMk_nhds hz.smooth.continuousAt.tendsto
  filter_upwards [hc.eventually h.neighborhood,
    hc.eventually ((h.smooth _ right_mem_uIcc).eventually (by simp)),
    hz.signal.eventually (by simp),hz.smooth.eventually (by simp),hz.match_eq.eventually_nhds]
    with t ht hs hj hd he
  have hv := along_input (hs.differentiableAt (by norm_num)) (C2.d hd) ht
  have h₁ := (hv.congr_of_eventuallyEq
    (show (fun s => φ s (z s)) =ᶠ[𝓝 t] j from he).symm).unique (C2.d hj)
  rw [he.self_of_nhds] at h₁
  linarith only [h₁]

theorem first : V φ T x*deriv z T = deriv j T-F T (j T) := by
  simpa only [hz.end_eq] using (hz.moving h).self_of_nhds

theorem second (hp : Partials F G H a T x φ) {w : ℝ}
    (hs : HasDerivAt (fun t => F t (j t)) w T) :
    (G T (φ T x)*V φ T x + V (V φ) T x*deriv z T)*deriv z T +
      V φ T x*dd z T = dd j T - w := by
  have hc : DifferentiableAt ℝ (uncurry (V φ)) (T,z T) := by
    rw [hz.end_eq]; exact (cont_V (n := 2) (h.smooth _ right_mem_uIcc)).differentiableAt (by norm_num)
  have hv := h.d_ode hp right_mem_uIcc
  have hh : HasDerivAt (fun t => V φ t (z T)) (G T (φ T x) * V φ T x) T := by
    rw [hz.end_eq]; exact hv
  have hr := (along_input hc hz.smooth.d hh).mul hz.smooth.dd
  have hm : (fun t => V φ t (z t)*deriv z t) =ᶠ[𝓝 T] fun t => deriv j t-F t (j t) := hz.moving h
  have he := (hr.congr_of_eventuallyEq hm.symm).unique (hz.signal.dd.sub hs)
  simpa only [hz.end_eq] using he

end Depart

end DH5.Scalar
end
