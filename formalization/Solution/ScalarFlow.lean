module

public import Solution.Variation
public import I41.Common.Flow

/-! ### A scalar flow germ on a prescribed interval -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar
open Variation

abbrev Eqn := ℝ → ℝ → ℝ

/-- A family of genuine solutions on a neighborhood of a compact trajectory.
The start and end parameters may be reversed. -/
structure Flow (F : Eqn) (a b x : ℝ) (φ : Eqn) : Prop where
  start : ∀ᶠ z in 𝓝 x, φ a z = z
  smooth : ∀ t ∈ uIcc a b, ContDiffAt ℝ 3 (uncurry φ) (t,x)
  ode : ∀ t ∈ uIcc a b, ∀ᶠ z in 𝓝 x, HasDerivAt (fun r => φ r z) (F t (φ t z)) t

structure Partials (F G H : Eqn) (a b x : ℝ) (φ : Eqn) : Prop where
  first : ∀ t ∈ uIcc a b, ∀ᶠ w in 𝓝 (φ t x), HasDerivAt (F t) (G t w) w
  second : ∀ t ∈ uIcc a b, HasDerivAt (G t) (H t (φ t x)) (φ t x)

variable {a b t x : ℝ} {F G H φ : Eqn}

theorem first (h : ContDiffAt ℝ 2 (uncurry φ) (t,x))
    (ht : ∀ᶠ z in 𝓝 x, HasDerivAt (fun r => φ r z) (F t (φ t z)) t)
    (hg : HasDerivAt (F t) (G t (φ t x)) (φ t x)) :
    HasDerivAt (fun r => V φ r x) (G t (φ t x)*V φ t x) t := by
  have hd := dx (h.differentiableAt (by norm_num))
  have hx : HasDerivAt (φ t) (V φ t x) x := hd.differentiableAt.hasDerivAt
  exact mixed h ht (hg.comp x hx)

namespace Flow
variable (h : Flow F a b x φ)
include h

theorem solution (ht : t ∈ uIcc a b) :
    HasDerivAt (fun r => φ r x) (F t (φ t x)) t := (h.ode t ht).self_of_nhds

theorem same : φ a x = x := h.start.self_of_nhds

theorem d_start : V φ a x = 1 := by
  exact (hasDerivAt_id' x).congr_of_eventuallyEq h.start |>.deriv

theorem dd_start : V (V φ) a x = 0 := by
  have he : V φ a =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [h.start.eventually_nhds] with z hz
    exact ((hasDerivAt_id' z).congr_of_eventuallyEq hz).deriv
  exact ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq he).deriv

theorem d (ht : t ∈ uIcc a b) : HasDerivAt (φ t) (V φ t x) x :=
  (dx ((h.smooth t ht).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

theorem dd (ht : t ∈ uIcc a b) : HasDerivAt (V φ t) (V (V φ) t x) x :=
  (dx ((cont_V (n := 2) (h.smooth t ht)).differentiableAt (by norm_num))).differentiableAt.hasDerivAt

theorem transition (ht : t ∈ uIcc a b) : ContDiffAt ℝ 3 (φ t) x :=
  (h.smooth t ht).comp x (show ContDiffAt ℝ 3 (fun z => (t,z)) x from by fun_prop)

variable (hp : Partials F G H a b x φ)
include hp

theorem d_ode (ht : t ∈ uIcc a b) :
    HasDerivAt (fun r => V φ r x) (G t (φ t x)*V φ t x) t :=
  first ((h.smooth _ ht).of_le (by norm_num)) (h.ode t ht) (hp.first t ht).self_of_nhds

theorem dd_ode (ht : t ∈ uIcc a b) :
    HasDerivAt (fun r => V (V φ) r x)
      (H t (φ t x)*V φ t x*V φ t x + G t (φ t x)*V (V φ) t x) t := by
  have he : ∀ᶠ z in 𝓝 x, HasDerivAt (fun r => V φ r z) (G t (φ t z)*V φ t z) t := by
    have hd : ContDiffAt ℝ 2 (uncurry φ) (t,x) := (h.smooth _ ht).of_le (by norm_num)
    have ht' : Tendsto (fun z => (t,z)) (𝓝 x) (𝓝 (t,x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht'.eventually (hd.eventually (by simp)),(h.ode t ht).eventually_nhds,
      (h.d ht).continuousAt.eventually (hp.first t ht)] with z hz hv hw
    exact first hz hv hw
  exact mixed (cont_V (n := 2) (h.smooth t ht)) he
    (((hp.second t ht).comp x (h.d ht)).mul (h.dd ht))

end Flow
end DH5.Scalar
end
