module

public import Solution.RampArea

/-! ### State and tilt variations in the logarithmic abscissa clock -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

theorem quotient_bound {x y C : ℝ} (hc : 0 ≤ C) (hx : |x| ≤ C*|y|) :
    ∃ r, |r| ≤ C ∧ x = r*y := by
  by_cases h : y = 0
  · rw [h,abs_zero,mul_zero,abs_nonpos_iff] at hx
    exact ⟨0,by simpa,by simp [hx]⟩
  exact ⟨x/y,by rwa [abs_div,div_le_iff₀ (abs_pos.mpr h)],(div_mul_cancel₀ _ h).symm⟩

namespace Law.RampArea
variable {L : Law} {j δ M x y z e c d : ℝ} {q : Param} (h : L.RampArea j δ M)
include h

theorem pos : 0 < M := one_pos.trans h.large

theorem value (hj : sense j) (hq : Close δ q) (hz : Real.exp z ≤ δ)
    (hx : |x-atRoot j| ≤ δ) :
    L.BoundsAt j M ((q,signed j z),x) :=
  h.slope _ (mem_patch.mpr ⟨⟨hq,(abs_signed hj z).trans_le hz⟩,hx⟩)

theorem formula (hj : sense j) (hq : Close δ q) (hz : Real.exp z ≤ δ)
    (hx : |x-atRoot j| ≤ δ) :
    (L.ramp j).rhs q z x =
      q.2.1*L.remainder (q,signed j z) x+signed j z*basePart (q,signed j z) x :=
  let h' := h.value hj hq hz hx
  L.ramp_eq _ _ _ _ h'.regular h'.sum

theorem secant (hj : sense j) (hq : Close δ (c,e,d)) (he : 0 < e)
    (hz : Real.exp z ≤ δ) (hx : |x-atRoot j| ≤ δ) (hy : |y-atRoot j| ≤ δ) :
    ∃ r ∈ Icc (-2*L.rate j*e-M*Real.exp z) (-(L.rate j/2)*e+M*Real.exp z),
      (L.ramp j).rhs (c,e,d) z y - (L.ramp j).rhs (c,e,d) z x = r*(y-x) := by
  let p : Param × ℝ := ((c,e,d),signed j z)
  obtain ⟨r,hm,hh⟩ := slope_of_bounds (f := L.remainder p) (x := x) (y := y)
    fun _ ht => (h.value hj hq hz (abs_between hx hy ht)).main
  have hk {s} (hs : |s-atRoot j| ≤ δ) : patch δ j (p,s) :=
    mem_patch.mpr ⟨⟨hq,(abs_signed hj z).trans_le hz⟩,hs⟩
  have hv := (h.lip (p,y) (p,x) (hk hy) (hk hx)).2
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq] at hv
  obtain ⟨k,hk',hg⟩ := quotient_bound h.pos.le hv
  have hB : |signed j z * k| ≤ M*Real.exp z := by
    rw [abs_mul,abs_signed hj,mul_comm]
    exact mul_le_mul_of_nonneg_right hk' (Real.exp_pos _).le
  refine ⟨e*r+signed j z*k,⟨?_,?_⟩,?_⟩
  · linarith only [(abs_le.mp hB).1,mul_le_mul_of_nonneg_right hm.1 he.le]
  · linarith only [(abs_le.mp hB).2,mul_le_mul_of_nonneg_right hm.2 he.le]
  rw [h.formula hj hq hz hy,h.formula hj hq hz hx]
  change e*L.remainder p y+signed j z*basePart p y-(e*L.remainder p x+signed j z*basePart p x) = _
  dsimp only [uncurry_apply_pair] at hg
  linear_combination e*hh+signed j z*hg

theorem tilt (hj : sense j) (hq : Close δ (c,e,d)) (hz : Real.exp z ≤ δ)
    (hx : |x-atRoot j| ≤ δ) :
    |(L.ramp j).rhs (c,e,d) z x - (L.ramp j).rhs (c,e,0) z x| ≤ |e| *(M*|d|) := by
  have hi := (abs_signed hj z).trans_le hz
  have hh := (h.lip (((c,e,d),signed j z),x) (((c,e,0),signed j z),x)
    (mem_patch.mpr ⟨⟨hq,hi⟩,hx⟩) (mem_patch.mpr ⟨⟨hq.flat,hi⟩,hx⟩)).1
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Prod.dist_eq,dist_self,
    max_eq_left dist_nonneg,tilt_dist] at hh
  rw [h.formula hj hq hz hx,h.formula hj hq.flat hz hx]
  dsimp [basePart]
  rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

end Law.RampArea

end DH5.Three
end
