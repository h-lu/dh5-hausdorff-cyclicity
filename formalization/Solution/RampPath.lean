module

public import Solution.RampBox

/-! ### Existence and quantitative tracking up to the fixed exit cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {J : Cuts} {j δ M e c d z Z t : ℝ} {q : Param} {u : ℝ → ℝ}

theorem Ready.flat (h : L.Ready j δ M (c,e,d)) : L.Ready j δ M (c,e,0) :=
  ⟨h.near.flat,h.root,by simpa [tiltSize] using
    ((abs_nonneg _).trans h.root : 0 ≤ L.h/4),h.pos,h.small⟩

theorem RampArea.ready (h : L.RampArea j δ M) (hb : L.Basic) :
    ∀ᶠ q in 𝓝 center, 0 < q.2.1 → L.Ready j δ M q := by
  have hc : Continuous (fun q : Param => L.tiltSize j M q.2.2) := by unfold tiltSize; fun_prop
  have hx : Continuous (fun q : Param => |q.1-1|) := by fun_prop
  filter_upwards [Metric.ball_mem_nhds center h.small,(hx.tendsto center).eventually_lt_const
    (show |center.1-1| < L.h/4 by simpa [center] using hb.height),(hc.tendsto center).eventually_lt_const
      (show L.tiltSize j M center.2.2 < L.h/4 by simpa [tiltSize,center] using hb.height),
    ((continuous_snd.fst : Continuous (fun q : Param => q.2.1)).tendsto center).eventually_lt_const
      (show center.2.1 < 1 by norm_num [center])] with q h₁ h₂ h₃ h₄ h₅
  exact ⟨close_dist.mpr (Metric.mem_ball.mp h₁).le,h₂.le,h₃.le,h₅,h₄.le⟩

namespace RampBox
variable (h : L.RampBox J j δ M)
include h

theorem factor (ht : t ≤ J.Z) : Real.exp (M*Real.exp t) ≤ 2 :=
  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht)
    h.toRampArea.pos.le)).trans h.upper

theorem track (hq : L.Ready j δ M q) (hz : Z ≤ J.Z) (hu : L.RampPath j q z Z u) :
    |u Z-root j q.1| ≤ 4*L.h*decay (L.rate j/2*q.2.1) z Z +
      4*M*Real.exp Z + 2*L.tiltSize j M q.2.2 := by
  have hp := h.toRampArea.pos
  have hr := h.rate
  have hh := h.basic.height
  refine (h.tracking hq hz hu).trans ?_
  convert! mul_le_mul_of_nonneg_left (h.factor hz)
    (show 0 ≤ 2*L.h*decay (L.rate j/2*q.2.1) z Z + 2*M*Real.exp Z + L.tiltSize j M q.2.2 by
      unfold decay tiltSize; positivity) using 1
  ring

theorem path (hq : L.Ready j δ M q) (hz : z ≤ J.Z) :
    ∃ u, L.RampPath j q z J.Z u := by
  have hp := h.toRampArea.pos
  have hh := h.basic.height
  have hs : |L.ray j-atRoot j| < 8*L.h := by
    rw [L.ray_eq h.sign,add_sub_cancel_left,abs_mul,
      (show |j| = 1 by rcases h.sign with he|he <;> simp [he]),one_mul,abs_of_pos hh]
    linarith
  suffices ∃ u, (L.ramp j).Path J.Z (q,z,L.ray j) u ∧
      ∀ t ∈ Icc z J.Z, |u t-atRoot j| ≤ 8*L.h by
    obtain ⟨u,hu,hh'⟩ := this
    exact ⟨u,hz,hu,hh'⟩
  apply System.strip hz hs
  · intro t ht y hy
    exact (h.toRampArea.value h.sign hq.near ((Real.exp_le_exp.mpr ht.2).trans h.chart)
      (hy.trans h.room)).regular
  intro s hs' u hu hr
  have ht := h.track hq hs'.2 (show L.RampPath j q z s u from ⟨hs'.1,hu,hr⟩)
  have ha := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs'.2)
    (show 0 ≤ 2*M by positivity)).trans h.tiny
  have hb := mul_le_of_le_one_right (show 0 ≤ 4*L.h by positivity)
    (decay_le (h.mu hq.pos).le hs'.1)
  refine (abs_sub_le _ (root j q.1) _).trans_lt ?_
  linarith only [ht,hq.tilt,(root_dist j q.1).trans hq.root,ha,hb,hh]

end RampBox

end DH5.Three.Law
end
