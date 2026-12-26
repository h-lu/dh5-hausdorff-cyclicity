module

public import Solution.RampPath

/-! ### Dependence on tilt and a moving launch in the two saddle passages -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law.RampBox

open Line.Core
variable {L : Law} {J : Cuts} {j δ M e c d z Z t : ℝ} {q : Param} {u v : ℝ → ℝ}
    (h : L.RampBox J j δ M)
include h

theorem motion (hq : L.Ready j δ M q) (hu : L.RampPath j q z J.Z u) (ht : t ∈ Icc z J.Z) :
    |u t-L.ray j| ≤ (t-z)*(2*M) := by
  rw [← hu.init]
  apply oscillation ht.1
  intro s hs
  have hs' : s ∈ Icc z J.Z := ⟨hs.1,hs.2.trans ht.2⟩
  have he := Real.exp_le_exp.mpr hs'.2
  exact ⟨_,hu.ode hs',h.toRampArea.speed h.sign hq.near (by rw [abs_of_pos hq.pos]; exact hq.small)
    (he.trans h.chart) (he.trans h.end_small) ((hu.inside _ hs').trans h.room)⟩

theorem joint (hq : L.Ready j δ M (c,e,d)) (hu : L.RampPath j (c,e,d) z J.Z u)
    (hv : L.RampPath j (c,e,0) Z J.Z v) :
    |u (max z Z)-v (max z Z)| ≤ 2*M*|z-Z| := by
  rcases le_total z Z with hz|hz
  · rw [max_eq_right hz,hv.init,abs_sub_comm z,abs_of_nonneg (sub_nonneg.mpr hz),mul_comm]
    exact h.motion hq hu ⟨hz,hv.start⟩
  rw [max_eq_left hz,hu.init,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hz),mul_comm]
  exact h.motion hq.flat hv ⟨hz,hu.start⟩

theorem change (hq : L.Ready j δ M (c,e,d)) (hz : z ≤ J.Z) (hZ : Z ≤ J.Z) :
    |L.land J (c,e,d) j z-L.land J (c,e,0) j Z| ≤
      4*M*|z-Z| + 2*L.tiltSize j M d := by
  obtain ⟨u,hu⟩ := h.path hq hz
  obtain ⟨v,hv⟩ := h.path hq.flat hZ
  rw [land,land,hu.path.exit,hv.path.exit]
  have he : 0 < e := hq.pos
  have hr := h.rate
  have hp := h.toRampArea.pos
  have he' : 0 ≤ L.tiltSize j M d := by unfold tiltSize; positivity
  have hh := h.joint hq hu hv
  have hs : |u J.Z-v J.Z| ≤
      (2*M*|z-Z| * decay (L.rate j/2*e) (max z Z) J.Z+0*Real.exp J.Z+L.tiltSize j M d)*
        Real.exp (M*Real.exp J.Z) := by
    refine envelope (u := u-v) (max_le hz hZ) hp.le (h.mu he) (by positivity)
      le_rfl he' hh ?_
    intro t ht
    have ht₁ := Icc_subset_Icc_left (le_max_left z Z) ht
    have ht₂ := Icc_subset_Icc_left (le_max_right z Z) ht
    have h₁ := (hu.inside _ ht₁).trans h.room
    have h₂ := (hv.inside _ ht₂).trans h.room
    have ht' := (Real.exp_le_exp.mpr ht.2).trans h.chart
    obtain ⟨α,hα,ha⟩ := h.toRampArea.secant h.sign hq.near he ht' h₂ h₁
    have hd := h.toRampArea.tilt h.sign hq.near ht' h₂
    refine ⟨α,(L.ramp j).rhs (c,e,d) t (v t)-(L.ramp j).rhs (c,e,0) t (v t),
      ?_,by linarith only [hα.2],?_⟩
    · convert! (hu.ode ht₁).sub (hv.ode ht₂) using 1
      rw [Pi.sub_apply,← ha]
      ring
    rw [zero_mul,zero_add,tiltSize,show L.rate j/2*e*(2*M*|d|/L.rate j) =
      |e| *(M*|d|) by rw [abs_of_pos he]; field_simp]
    exact hd
  refine hs.trans ((mul_le_mul_of_nonneg_left h.upper (by unfold decay; positivity)).trans ?_)
  linarith only [mul_le_of_le_one_right (show 0 ≤ 2*M*|z-Z| by positivity)
    (decay_le (h.mu he).le (max_le hz hZ))]

end DH5.Three.Law.RampBox
end
