module

public import Solution.LogFlux

/-! ### Field estimates on the outer and inner parts of the horizontal turn -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope

structure Shallow (p : Params) : Prop where
  scale : 0 < μ p
  tiny : μ p ≤ 1/4096
  delta : 0 < p.δ
  small : p.δ ≤ 1/1048576
  quad : |p.a₂| ≤ 1/1048576
  eps : p.ε^2 ≤ 1/4096

theorem shallow {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    ∀ᶠ i in atTop, Shallow (p i) := by
  have he := h.norm.2.1.pow 2
  obtain ⟨_,ha,hd⟩ := h.limit (Or.inl rfl)
  filter_upwards [mu_positive h,(mu_limit h).eventually_lt_const (by norm_num : (0:ℝ) < 1/4096),
    h.roots.1,hd.eventually_lt_const (by norm_num : (0:ℝ) < 1/1048576),
    ha.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1/1048576),
    he.eventually_lt_const (by norm_num : (0:ℝ)^2 < 1/4096)] with i hi hj hk hl hm hn
  exact ⟨hi,hj.le,hk.1,hl.le,hm.le,hn.le⟩

namespace Shallow

variable {p : Params} {s : ℝ} (h : Shallow p)
include h

theorem m (hs : s ≤ 64) : 0 < m₁ p s ∧ 3*p.ε^2*s-1 ≤ 0 := by
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg p.ε)
  unfold m₁
  constructor <;> linarith only [hh,h.eps]

theorem data (hs : s ∈ Icc (μ p) 64) :
    M p s ≤ 2 ∧ 3/4*s ≤ P p s ∧ 0 < m₁ p s ∧ m₁ p s ≤ 1 ∧ G p s ≤ s/4 := by
  have hp := h.scale.trans_le hs.1
  have hy : s^2 ≤ 4096 := by linarith only [pow_le_pow_left₀ hp.le hs.2 2]
  have ha : μ p ≤ 1/4096 := h.tiny
  have hc := h.small
  have h₂ := h.quad
  have hg₀ := (le_abs_self _).trans ((a₀ p).trans
    (show μ p^2 ≤ 1/4096*s by rw [sq]; exact mul_le_mul ha hs.1 h.scale.le (by norm_num)))
  have hg₁ := (le_abs_self _).trans ((a₁ p).trans ha)
  have hg₂ := (le_abs_self _).trans h₂
  have ht := mul_le_mul hc hs.2 hp.le (by norm_num)
  refine ⟨?_,?_,(h.m hs.2).1,?_,?_⟩
  · unfold M; linarith only [mul_le_mul h.eps hy (sq_nonneg s) (by norm_num)]
  · unfold P; linarith only [mul_le_mul_of_nonneg_right ht hp.le,hp]
  · exact sub_le_self _ (by positivity)
  unfold G
  linarith only [hg₀,hp,mul_le_mul_of_nonneg_right hg₁ hp.le,
    mul_le_mul_of_nonneg_right (mul_le_mul hg₂ hs.2 hp.le (by norm_num)) hp.le,
    mul_le_mul_of_nonneg_right (mul_le_mul hc hy (sq_nonneg s) (by norm_num)) hp.le]

theorem positive (hs : s ∈ Icc (μ p) 64) : 0 < H p s := by
  obtain ⟨_,hp,hm,hm',hg⟩ := h.data hs
  have hv := h.scale.trans_le hs.1
  have hu := (mul_le_mul_of_nonneg_left hg hm.le).trans (mul_le_of_le_one_left
    (show 0 ≤ s/4 by positivity) hm')
  have he := le_mul_of_one_le_left (show 0 ≤ P p s by linarith only [hp,hv]) (M_ge p s)
  change 0 < M p s*P p s-m₁ p s*G p s
  linarith only [hu,he,hp,hv]

end Shallow

end DH5.Infinity
end
