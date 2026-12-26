module

public import Solution.PlaneFlow

/-! ### Derivatives at a moving arrival time in a planar flow -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Plane

open Scalar Variation
variable {L : Law} {x T t : ℝ} {j τ : ℝ → ℝ} {X Y : Eqn} (h : Flow L j x T X Y)

def det (L : Law) (X Y : Eqn) (t x : ℝ) :=
  L.f (X t x) (Y t x)*V Y t x-L.g (X t x) (Y t x)*V X t x

def terminal (Y : Eqn) (τ : ℝ → ℝ) := fun z => Y (τ z) z

namespace Flow
include h

theorem at_time (ht : t ∈ Icc 0 T) :
    ∀ᶠ z in 𝓝 x, Solves L (fun s => X s z) (fun s => Y s z) t :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (h.ode _ ht)

theorem sol (ht : t ∈ Icc 0 T) :
    Solves L (fun s => X s x) (fun s => Y s x) t :=
  (h.at_time ht).self_of_nhds

theorem arrive (ht : 0 < T) (hn : L.f (X T x) (Y T x) ≠ 0) :
    ∃ τ, Arrive X T x τ := by
  let H := fun p : Point => X p.2 p.1-X T x
  have hi := right_mem_Icc.mpr ht.le
  have hc : ContDiffAt ℝ 2 H (x,T) :=
    (((h.smooth T hi).1.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).comp
      (x,T) (show ContDiffAt ℝ 2 (fun p : Point => (p.2,p.1)) _ by fun_prop)).sub contDiffAt_const
  obtain ⟨τ,he,hc',hh,_⟩ := implicit_scalar hc (by norm_num) (sub_self _)
    ((h.sol hi).1.sub_const _) hn
  exact ⟨τ,hc',he,hh.mono fun _ hz => sub_eq_zero.mp hz⟩

theorem terminal_smooth (ht : 0 < T) (ha : Arrive X T x τ) :
    C2 (terminal Y τ) x := by
  have hc := (h.smooth T (right_mem_Icc.mpr ht.le)).2.of_le
    (by norm_num : (2:WithTop ℕ∞) ≤ 3)
  rw [← ha.2.1] at hc
  exact hc.comp (f := fun z => (τ z,z)) x (ha.1.prodMk contDiffAt_id)

theorem derivatives (ht : 0 < T) (ha : Arrive X T x τ) :
    ∀ᶠ z in 𝓝 x,
      L.f (X (τ z) z) (Y (τ z) z)*deriv τ z+V X (τ z) z = 0 ∧
      deriv (terminal Y τ) z * L.f (X (τ z) z) (Y (τ z) z) = det L X Y (τ z) z := by
  have hc : Tendsto (fun z => (τ z,z)) (𝓝 x) (𝓝 (T,x)) := by
    rw [← ha.2.1]; exact ha.1.continuousAt.tendsto.prodMk_nhds tendsto_id
  have hi := right_mem_Icc.mpr ht.le
  filter_upwards [hc.eventually (h.ode T hi),hc.eventually ((h.smooth T hi).1.eventually (by simp)),
    hc.eventually ((h.smooth T hi).2.eventually (by simp)),ha.1.eventually (by simp),
    ha.2.2.eventually_nhds] with z hz hs hu hd he
  have hx := along_graph (hs.differentiableAt (by norm_num)) (C2.d hd) hz.1
  have hy := along_graph (hu.differentiableAt (by norm_num)) (C2.d hd) hz.2
  have hh := (hx.congr_of_eventuallyEq
    (show (fun r => X (τ r) r) =ᶠ[𝓝 z] fun _ => X T x from he).symm).unique (hasDerivAt_const _ _)
  refine ⟨hh,?_⟩
  unfold terminal
  rw [hy.deriv,det]
  dsimp only at hh ⊢
  linear_combination L.g (X (τ z) z) (Y (τ z) z) * hh

theorem first (ht : 0 < T) (ha : Arrive X T x τ) :
    L.f (X T x) (Y T x)*deriv τ x+V X T x = 0 ∧
      deriv (terminal Y τ) x * L.f (X T x) (Y T x) = det L X Y T x := by
  simpa only [ha.2.1] using (h.derivatives ht ha).self_of_nhds

end Flow

end DH5.Plane
end
