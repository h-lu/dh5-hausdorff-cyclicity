module

public import Solution.RootSlope

/-! ### Coefficient bounds from symmetric angular tests and finite roots -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Pre

variable {p : Params} {C : Orbit}

theorem Good.finiteDirections (hg : Good p C) : DH5.finiteDirections p := by
  refine ⟨hg.delta_pos,fun he => ?_⟩
  apply (hg.finite (b := false) (u := 0) (v := 1) (Or.inr one_ne_zero) ?_).1 rfl
  dsimp [poly,homH]
  linarith only [he]

theorem has_direction (p : Params) (b : Bool) :
    ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ poly p b u v = 0 := by
  let f := fun t : ℝ => poly p b t (1-t^2)
  have hc : Continuous f := by cases b <;> simp [f,poly,homG,homH] <;> fun_prop
  have he : f (-1) = -f 1 := by
    have e := poly_smul p b 1 0 (-1)
    norm_num [f] at *
    exact e
  have hex : ∃ t, f t = 0 := by
    rcases le_total 0 (f 1) with h|h
    · exact intermediate_value_univ (-1) 1 hc ⟨by linarith,h⟩
    exact intermediate_value_univ 1 (-1) hc ⟨h,by linarith⟩
  obtain ⟨t,ht⟩ := hex
  refine ⟨t,1-t^2, or_iff_not_imp_left.mpr ?_,ht⟩
  simp_all only [not_not]
  intro hz
  norm_num [hz]

theorem poly_one_G (p : Params) (s : ℝ) : poly p true 1 s = G p s := by
  simp [poly,homG,G]
  ring

theorem poly_one_H (p : Params) (s : ℝ) : poly p false 1 s = H p s := by
  simp [poly,homH,H,M,P,G]
  ring

theorem Good.root_G (hg : Good p C) :
    ∃ s, G p s = 0 ∧ |s| ≤ 12 ∧ s ∈ Ioo (-margin p C) (1+margin p C) := by
  obtain ⟨u,v,hne,h⟩ := has_direction p true
  obtain ⟨-,hh,hb,hm⟩ := hg.root hne h
  rw [poly_one_G] at hh
  exact ⟨v/u,hh,hb,hm⟩

theorem Good.root_H (hg : Good p C) :
    ∃ s, H p s = 0 ∧ |s| ≤ 12 ∧ -s ∈ Ioo (-margin p C) (1+margin p C) := by
  obtain ⟨u,v,hne,h⟩ := has_direction p false
  obtain ⟨-,hh,hb,hm⟩ := hg.root hne h
  rw [poly_one_H] at hh
  exact ⟨v/u,hh,hb,hm⟩

theorem Good.locate (hg : Good p C) {ζ : ℝ} (hm : margin p C < ζ) :
    rootLocation p ζ := by
  intro u v hne
  constructor
  · intro h
    obtain ⟨hu,hh,_,hs⟩ := hg.root (b := true) hne h
    rw [poly_one_G] at hh
    change v/u ∈ Ioo _ _ at hs
    exact ⟨hu,hh,by constructor <;> linarith only [hm,hs.1,hs.2]⟩
  · intro h
    obtain ⟨hu,hh,_,hs⟩ := hg.root (b := false) hne h
    rw [poly_one_H] at hh
    change -(v/u) ∈ Ioo _ _ at hs
    exact ⟨hu,hh,by constructor <;> linarith only [hm,hs.1,hs.2]⟩

theorem Good.intercept (hg : Good p C) {K : ℝ} (hK : |p.a₁| ≤ K) :
    |p.a₀| ≤ K*12 + 12^2 + 12^3 := by
  obtain ⟨s,he,hs,_⟩ := hg.root_G
  have h₁ : |p.a₁*s| ≤ K*12 := by
    rw [abs_mul]
    exact mul_le_mul hK hs (abs_nonneg _) ((abs_nonneg _).trans hK)
  have h₂ : |p.a₂*s^2| ≤ 12^2 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith [hg.c])).trans
      (pow_le_pow_left₀ (abs_nonneg _) hs 2)
  have h₃ : |p.δ*s^3| ≤ 12^3 := by
    have hδ : |p.δ| ≤ 1 := by
      have h := hg.d
      rw [abs_div,abs_of_pos hg.eps,div_le_iff₀ hg.eps] at h
      linarith [hg.small]
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (by positivity) hδ).trans (pow_le_pow_left₀ (abs_nonneg _) hs 3)
  unfold G at he
  rw [abs_le] at *
  constructor <;> linarith only [he,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

/-- Adding the two angular inequalities cancels both odd powers of x. -/
theorem Good.angle_pair (hg : Good p C) (y : ℝ) :
    0 < (1+y^2) * (max (-y) 0 + Gauge.spread C m₀ * (1+|y|)) +
      p.a₁*y + p.δ/p.ε^2*y^3 := by
  have ha := angular_poly hg.eps hg.orbit (x := 1) (y := y) (by simp)
  have hb := angular_poly hg.eps hg.orbit (x := -1) (y := y) (by simp)
  have hh (x : ℝ) (hx : |x| = 1) :
      (1+y^2) * rad C m₀ (x,y) ≤
       (1+y^2) * (max (-y) 0 + Gauge.spread C m₀ * (1+|y|)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := (abs_le.mp (Gauge.approx hg.orbit (zero p) (x,y))).2
    simp only [Gauge.limit,Gauge.weight,hx] at h
    exact sub_le_iff_le_add'.mp h
  linarith only [ha,hb,hh 1 (by norm_num),hh (-1) (by norm_num)]

theorem Good.coeff (hg : Good p C) {K t : ℝ}
    (hK : 0 < K) (hd : |p.δ| ≤ K * p.ε^2)
    (ht : 0 < t) (ht' : t < 1) (hs : Gauge.spread C m₀ ≤ t^3) :
    p.a₁ ∈ Ioo (-((K+5)*t^2)) (1+(K+5)*t^2) := by
  have hδ : 0 < p.δ/p.ε^2 := div_pos hg.delta_pos (sq_pos_of_pos hg.eps)
  have hu : p.δ/p.ε^2 ≤ K := (div_le_iff₀ (sq_pos_of_pos hg.eps)).mpr ((le_abs_self _).trans hd)
  have he : (1+t^2) * (Gauge.spread C m₀ * (1+t)) ≤ 4*t^3 := by
    rw [show 4*t^3 = 2 * (t^3 * 2) by ring]
    have hpos := Gauge.spread_nonneg hg.orbit.2
    exact mul_le_mul (by nlinarith) (mul_le_mul hs (by linarith) (by positivity) (by positivity))
      (by positivity) (by norm_num)
  have h₁ := hg.angle_pair t
  have h₂ := hg.angle_pair (-t)
  rw [abs_of_pos ht,max_eq_right (neg_nonpos.mpr ht.le)] at h₁
  rw [abs_neg,abs_of_pos ht,neg_neg,max_eq_left ht.le] at h₂
  constructor
  · apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [he,h₁,mul_le_mul_of_nonneg_right hu (show 0 ≤ t^3 by positivity),
      show 0 < t^3 by positivity]
  · apply lt_of_mul_lt_mul_right _ ht.le
    linarith only [he,h₂,show 0 < p.δ/p.ε^2*t^3 by positivity,show 0 < K*t^3 by positivity]

end DH5.Pre
end
