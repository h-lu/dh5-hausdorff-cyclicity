module

public import Solution.SlopeDistortion

/-! ### A smooth family criterion for the two secant coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Track

structure Fine (k j r s b : ℝ) : Prop where
  small : |k| ≤ 1/1024 ∧ |j| ≤ 1/1024 ∧ |r| ≤ 1/1024 ∧ |s| ≤ 1/1024
  error : |k-j| ≤ b ∧ |r-s| ≤ b

theorem Fine.bound {k j r s b d e : ℝ} (h : Fine k j r s b) (hd : |d| ≤ 16) (he : |e| ≤ 16) :
    |k+r*d| ≤ 1/16 ∧ |j+s*e| ≤ 1/32 ∧ |j| ≤ 1/32 ∧ |r| ≤ 1 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h.small
  have hh {x y z : ℝ} (hx : |x| ≤ 1/1024) (hy : |y| ≤ 1/1024) (hz : |z| ≤ 16) :
      |x+y*z| ≤ 1/32 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [hx,mul_le_mul hy hz (abs_nonneg _) (by norm_num)]
  exact ⟨(hh h₀ h₂ hd).trans (by norm_num),hh h₁ h₃ he,h₁.trans (by norm_num),h₂.trans (by norm_num)⟩

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {u v : ι → E} {p : E} {b r : ι → ℝ}

theorem fine_lim {K D : E → ℝ} (hK : ContDiffAt ℝ 1 K p) (hD : ContDiffAt ℝ 1 D p)
    (hk : K p = 0) (hd : D p = 0)
    (hu : Tendsto u l (𝓝 p)) (hv : Tendsto v l (𝓝 p))
    (hb : Tendsto b l (𝓝 0)) (hp : ∀ᶠ i in l, 0 ≤ b i ∧ 0 ≤ r i)
    (he : ∀ᶠ i in l, dist (u i) (v i) ≤ (b i)^2*r i) :
    ∀ᶠ i in l, Fine (K (u i)) (K (v i)) (D (u i)) (D (v i)) (b i*r i) := by
  have ha : |K p| < 1/1024 := by rw [hk]; norm_num
  have ha' : |D p| < 1/1024 := by rw [hd]; norm_num
  filter_upwards [(hK.continuousAt.tendsto.comp hu).abs.eventually_lt_const ha,
    (hK.continuousAt.tendsto.comp hv).abs.eventually_lt_const ha,
    (hD.continuousAt.tendsto.comp hu).abs.eventually_lt_const ha',
    (hD.continuousAt.tendsto.comp hv).abs.eventually_lt_const ha',
    small_difference hK hu hv hb hp he,small_difference hD hu hv hb hp he] with i h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨⟨h₁.le,h₂.le,h₃.le,h₄.le⟩,h₅,h₆⟩

theorem small_pair {x y : ι → ℝ} {a : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hb : Tendsto b l (𝓝 0))
    (hr : ∀ᶠ i in l, r i ≤ 1 ∧ |y i-x i| ≤ b i^2*r i) : Tendsto y l (𝓝 a) := by
  apply tendsto_sum_zero hx
  have hh := hb.pow 2
  norm_num at hh
  exact abs_bound_zero hh (hr.mono fun _ hi => hi.2.trans
    (mul_le_of_le_one_right (sq_nonneg _) hi.1))

theorem terminal_ratio {F : Scalar.Eqn} {x y w B : ℝ → ℝ} {T b a : ℝ}
    (hp : Projection x B (deriv B) T b y) (hc : Control F B x T b)
    (hm : Motion F x T w) (hb : 0 < b) (ha : 128*b ≤ a) :
    |w T/B (y T)-1| ≤ Track.decay a T := by
  rw [hm.last]
  exact (hp.terminal_error hb hc).trans (decay_mono ha _)

end DH5.Guide
end
