module

public import Solution.TurnWidth

/-! ### Bounds for a turn with a positive scaled linear coefficient -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart LogSlope

structure Sharp (p : Params) (C : Orbit) (K : ℝ) (N : ℕ) : Prop where
  orbit : marked (normalField p) 0 C
  field : Shallow p
  small : slack C ≤ 1
  wide : 128 ≤ K
  narrow : K*μ p ≤ 1
  index : 0 < N
  inwards : LogSlope.width p C (-(K*μ p)) ≤ 1
  grows : ∀ s ∈ Icc (-(K*μ p)) (K*μ p), K*μ p ≤ N*gp p s
  crosses : μ p^2 ≤ G p (K*μ p)

variable {p : ℕ → Params} {C : ℕ → Orbit}

theorem sharp (h : Sequence p C 0) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∃ N : ℕ, 128 ≤ K ∧ 0 < N ∧
    ∀ᶠ i in atTop, c*μ (p i) ≤ (p i).a₁ → Sharp (p i) (C i) K N := by
  let K := max 128 (4/c)
  have hk : 128 ≤ K := le_max_left _ _
  have hp : 0 < K := by linarith only [hk]
  have hk₁ : 4 ≤ c*K := (div_le_iff₀' hc).mp (le_max_right _ _)
  obtain ⟨N,hn⟩ := exists_nat_gt (2*K/c)
  have hn₀ : 0 < N := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hn)
  have hn₁ := (div_lt_iff₀ hc).mp hn
  refine ⟨K,N,hk,hn₀,?_⟩
  have hu := (mu_limit h).const_mul K
  rw [mul_zero] at hu
  have ha := (h.limit (Or.inl rfl)).2.1.abs
  have h₁ := ha.mul_const (K^2)
  have h₂ := ha.mul_const (4*K)
  rw [abs_zero,zero_mul] at h₁ h₂
  have hw := width_small h (by simpa using! hu.neg :
    Tendsto (fun i => -(K*μ (p i))) atTop (𝓝 0))
  filter_upwards [shallow h,(slack_tendsto h.norm h.orbit).eventually_lt_const one_pos,
    hu.eventually_lt_const one_pos,hw.eventually_lt_const one_pos,
    h₁.eventually_lt_const one_pos,h₂.eventually_lt_const hc] with i hi hj hu' hw' h₁' h₂'
  intro he
  have hm := hi.scale
  have hd := hi.delta
  refine ⟨h.orbit i,hi,hj.le,hk,hu'.le,hn₀,hw'.le,?_,?_⟩
  · intro s hs
    have ht : -(c*μ (p i))/2 ≤ 2*(p i).a₂*s := by
      have hh := mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg (p i).a₂)
      rw [← abs_mul] at hh
      linarith only [hh,neg_le_abs ((p i).a₂*s),mul_lt_mul_of_pos_right h₂' hm]
    unfold gp
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N),mul_lt_mul_of_pos_right hn₁ hm,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (mul_nonneg hd.le (sq_nonneg s))]
  unfold G
  have h₀ := (neg_le_abs _).trans (a₀ (p i))
  have h₂₀ := mul_le_mul_of_nonneg_right (neg_le_abs (p i).a₂) (sq_nonneg (K*μ (p i)))
  linarith only [h₀,h₂₀,mul_lt_mul_of_pos_right h₁' (sq_pos_of_pos hm),
    mul_le_mul_of_nonneg_right hk₁ (sq_nonneg (μ (p i))),
    mul_le_mul_of_nonneg_right he (mul_nonneg hp.le hm.le),mul_pos hd (pow_pos (mul_pos hp hm) 3),
    sq_nonneg (μ (p i))]

end DH5.Infinity
end
