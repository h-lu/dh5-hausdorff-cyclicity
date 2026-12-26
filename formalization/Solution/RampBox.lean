module

public import Solution.ShotStrip

/-! ### Confinement data and uniform tracking in one logarithmic chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

structure RampBox (L : Law) (J : Cuts) (j δ M : ℝ) : Prop extends L.RampArea j δ M where
  basic : L.Basic
  sign : sense j
  room : 8*L.h ≤ δ
  chart : Real.exp J.Z ≤ δ
  tiny : 2*M*Real.exp J.Z ≤ L.h/4
  upper : Real.exp (M*Real.exp J.Z) ≤ 2

def tiltSize (L : Law) (j M d : ℝ) := 2*M*|d|/L.rate j

structure Ready (L : Law) (j δ M : ℝ) (q : Param) : Prop where
  near : Close δ q
  root : |q.1-1| ≤ L.h/4
  tilt : L.tiltSize j M q.2.2 ≤ L.h/4
  pos : 0 < q.2.1
  small : q.2.1 ≤ 1

structure RampPath (L : Law) (j : ℝ) (q : Param) (z Z : ℝ) (u : ℝ → ℝ) : Prop where
  start : z ≤ Z
  path : (L.ramp j).Path Z (q,z,L.ray j) u
  inside : ∀ t ∈ Icc z Z, |u t-atRoot j| ≤ 8*L.h

variable {L : Law} {J : Cuts} {j δ M e c d z Z t : ℝ} {q : Param} {u : ℝ → ℝ}

theorem RampPath.part (h : L.RampPath j q z Z u) (ht : t ∈ Icc z Z) :
    L.RampPath j q z t u := by
  have hs : Icc z t ⊆ Icc z Z := Icc_subset_Icc_right ht.2
  exact ⟨ht.1,(System.path_iff ht.1).mpr ⟨h.path.1,fun s h' =>
    ((System.path_iff h.start).mp h.path).2 s (hs h')⟩,fun _ h' => h.inside _ (hs h')⟩

theorem RampPath.ode (h : L.RampPath j q z Z u) (ht : t ∈ Icc z Z) :
    HasDerivAt u ((L.ramp j).rhs q t (u t)) t := (((System.path_iff h.start).mp h.path).2 _ ht).2

theorem RampPath.init (h : L.RampPath j q z Z u) : u z = L.ray j := h.path.1

namespace RampBox
variable (h : L.RampBox J j δ M)
include h

theorem rate : 0 < L.rate j := rate_pos h.basic.positive ⟨h.basic.middle,
  h.basic.limit.trans (by norm_num)⟩ j

theorem mu (he : 0 < e) : 0 < L.rate j/2*e := mul_pos (half_pos h.rate) he

theorem end_small : Real.exp J.Z ≤ 1 := by
  linarith only [h.tiny,h.basic.short,mul_le_mul_of_nonneg_right h.large.le (Real.exp_pos J.Z).le]

theorem input (hq : L.Ready j δ M q) : |L.ray j-root j q.1| ≤ 2*L.h := by
  rw [ray_eq L h.sign]
  have hd := (root_dist j q.1).trans hq.root
  have hh : |j*L.h| = L.h := by
    rcases h.sign with he|he <;> rw [he] <;> simp [abs_of_pos h.basic.height]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hh.le).1,
    (abs_le.mp hh.le).2,h.basic.height]

theorem tracking (hq : L.Ready j δ M q) (hz : Z ≤ J.Z) (hu : L.RampPath j q z Z u) :
    |u Z-root j q.1| ≤ (2*L.h*decay (L.rate j/2*q.2.1) z Z +
      2*M*Real.exp Z + L.tiltSize j M q.2.2)*Real.exp (M*Real.exp Z) := by
  have hp := h.toRampArea.pos
  have hr := h.rate
  have hh := h.basic.height
  refine envelope (u := fun t => u t-root j q.1) hu.start hp.le (h.mu hq.pos)
    (by positivity) (by positivity) (by unfold tiltSize; positivity) (by rw [hu.init]; exact h.input hq) ?_
  intro t ht
  have ht' := (Real.exp_le_exp.mpr (ht.2.trans hz)).trans h.chart
  obtain ⟨α,hα,ha⟩ := h.toRampArea.secant h.sign hq.near hq.pos ht'
    ((root_dist j q.1).trans hq.near.1) ((hu.inside _ ht).trans h.room)
  have hd := h.toRampArea.drift h.sign hq.near hq.pos hq.small ht'
  refine ⟨α,(L.ramp j).rhs q t (root j q.1),?_,by linarith only [hα.2],?_⟩
  · convert! (hu.ode ht).sub_const (root j q.1) using 1
    exact (sub_eq_iff_eq_add.mp ha).symm
  rw [tiltSize,show L.rate j/2*q.2.1*(2*M*|q.2.2|/L.rate j) = q.2.1*M*|q.2.2| by field_simp]
  exact hd

end RampBox

end DH5.Three.Law
end
