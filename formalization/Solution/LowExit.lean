module

public import Solution.LowDistance

/-! ### A lower transition between fixed sections with a uniform endpoint error -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

structure LowBox (L : Law) (J : Cuts) (κ δ M : ℝ) : Prop extends L.LowBound κ δ M where
  positive : 0 < J.N
  small_cut : 1/J.N ≤ δ/8

variable {L : Law} {J : Cuts} {κ δ M ε x y : ℝ} {q : Param}

def lowLimit (J : Cuts) : ℝ := 1+1/J.N
def lowErr (J : Cuts) (M ε : ℝ) := drop ε (-(1/J.N)) (1/J.N)+2*(M*ε^2)

theorem lowErr_limit (M : ℝ) (hn : 0 < J.N) :
    Tendsto (lowErr J M) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  unfold lowErr
  simpa using (drop_limit (one_div_pos.mpr hn)).add (((hh.pow 2).const_mul M).const_mul 2)

namespace LowBox
variable (h : L.LowBox J κ δ M)
include h

theorem cut : 1/J.N ≤ δ := h.small_cut.trans (by linarith only [h.small])

theorem near : ∀ᶠ q in 𝓝 center, ∀ ε > 0, q.2.1 = ε^2 → L.LowZone κ δ M ε q := by
  have hc : Continuous (fun q : Param => 2*M*q.2.1) := by fun_prop
  have hp : 2*M*center.2.1 < δ/4 := by simpa [center] using h.small
  filter_upwards [Metric.ball_mem_nhds center h.small,(hc.tendsto center).eventually_lt_const hp]
    with q hq he ε hε he'
  exact ⟨h.toLowBound,close_dist.mpr (Metric.mem_ball.mp hq).le,hε,he',by rw [← he']; exact he.le⟩

theorem out (he : L.LowZone κ δ M ε q) (hx : |x-1| ≤ δ/4) :
    L.bottom.Good (1/J.N) (q,-(1/J.N),x) ∧
    |L.below J q x-lowLimit J| ≤ lowErr J M ε := by
  obtain ⟨u,hu⟩ := he.path (one_div_pos.mpr h.positive) h.small_cut hx
  have hh := he.approach hu (fun _ hs => (abs_le.mpr hs).trans h.cut)
  have h₁ : |x-(1+ -(1/J.N))| ≤ 1 := abs_le.mpr (by
    have hi := one_div_pos.mpr h.positive
    constructor <;> linarith only [hi,h.small_cut,(abs_le.mp hx).1,(abs_le.mp hx).2,h.tiny])
  rw [below,hu.path.exit]
  exact ⟨hu.path.good,hh.trans (add_le_add_left (mul_le_of_le_one_left (Real.exp_pos _).le h₁) _)⟩

theorem lower (he : L.LowZone κ δ M ε q) (hx : |x-1| ≤ δ/4) (hy : |y-1| ≤ δ/4) (hh : x ≤ y) :
    (y-x)*Real.exp (-(κ*Real.pi)/ε) ≤ L.below J q y-L.below J q x := by
  obtain ⟨u,hu⟩ := he.path (one_div_pos.mpr h.positive) h.small_cut hx
  obtain ⟨v,hv⟩ := he.path (one_div_pos.mpr h.positive) h.small_cut hy
  rw [below,below,hu.path.exit,hv.path.exit]
  exact he.lower h.cut hu hv hh

theorem tilt (he : L.LowZone κ δ M ε q) (hx : |x-1| ≤ δ/4) (hy : |y-1| ≤ δ/4) :
    |L.below J q x-L.below J (q.1,q.2.1,0) y| ≤ |x-y|+2*(M*|q.2.2|) := by
  obtain ⟨u,hu⟩ := he.path (one_div_pos.mpr h.positive) h.small_cut hx
  obtain ⟨v,hv⟩ := he.flat.path (one_div_pos.mpr h.positive) h.small_cut hy
  rw [below,below,hu.path.exit,hv.path.exit]
  exact he.varying h.cut hu hv

end LowBox

end DH5.Three.Law
end
