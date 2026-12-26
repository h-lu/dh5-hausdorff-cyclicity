module

public import Solution.ShotCharts

/-! ### Physical time and its direction on the two upper charts -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {q : Param} {ε β t z z₀ z₁ j s : ℝ} {u : ℝ → ℝ}

theorem roof_lift (h : Models q ε β) (hd : HasDerivAt u (L.roof.rhs q t (u t)) t)
    (hp : 0 < L.high q t (u t)) :
    HasDerivAt (fun r => L.topPoint ε r (u r))
      (((1/4+L.h)*Real.exp (u t)/L.high q t (u t)/Real.cos β) •
      (L.X ε β q.1).eval (L.topPoint ε t (u t))) t := by
  have hv : HasDerivAt L.height (-(3/4)) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (3/4:ℝ)).const_sub (1/4+L.h))
  have he := L.det q (-t) (L.height t) (Real.exp (u t))
  change _ = L.high q t (u t) at he
  apply L.lift h ((hasDerivAt_id' t).neg) hv hd.exp (Real.exp_pos _).ne'
  · change -1*_ - -t*(_ * (-L.rise q t (u t)/L.high q t (u t))) = _
    unfold rise
    field_simp
    unfold height at *
    linear_combination 4*he
  change _ - _*(_ * (-L.rise q t (u t)/L.high q t (u t))) = _
  unfold rise
  field_simp
  unfold height at *
  linear_combination 3*he

theorem roof_move (h : Models q ε β) (hh : 0 < L.h) (hz : z₀ < z₁)
    (hu : ∀ t ∈ Icc z₀ z₁, 0 < L.high q t (u t) ∧ HasDerivAt u (L.roof.rhs q t (u t)) t) :
    Moves (L.X ε β q.1) (L.topPoint ε z₀ (u z₀)) (L.topPoint ε z₁ (u z₁)) := by
  apply move (τ := fun t => (1/4+L.h)*Real.exp (u t)/L.high q t (u t)/Real.cos β)
    (A := fun t => L.topPoint ε t (u t)) (a := z₀) (b := z₁)
  · rw [uIcc_of_le hz.le]
    intro t ht
    have hc := (hu t ht).2.continuousAt
    have hn := (hu t ht).1.ne'
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div_const
    apply ContinuousAt.div
    · fun_prop
    · unfold high height cross D P Q A B H; fun_prop
    exact hn
  · rw [uIcc_of_le hz.le]
    exact fun t ht => mul_pos (sub_pos.mpr hz) (div_pos
      (div_pos (mul_pos (by positivity) (Real.exp_pos _)) (hu t ht).1) h.forward)
  rw [uIcc_of_le hz.le]
  exact fun t ht => roof_lift h (hu _ ht).2 (hu _ ht).1

theorem ramp_lift (h : Models q ε β) (hd : HasDerivAt u ((L.ramp j).rhs q t (u t)) t)
    (hp : 0 < L.U q 1 (u t) (signed j t)) (hj : j ≠ 0) :
    HasDerivAt (fun r => sidePoint ε (u r) (signed j r))
      ((-signed j t/L.U q 1 (u t) (signed j t)/Real.cos β) •
        (L.X ε β q.1).eval (sidePoint ε (u t) (signed j t))) t := by
  have hn : signed j t ≠ 0 := mul_ne_zero hj (Real.exp_pos _).ne'
  have hv : HasDerivAt (signed j) (signed j t) t := by
    simpa only [mul_one] using! ((hasDerivAt_id' t).exp.const_mul j)
  apply L.lift h (hasDerivAt_const t (1:ℝ)) hd hv hn
  · field_simp; ring
  change -L.cross q 1 (u t) (signed j t)/L.U q 1 (u t) (signed j t)*_ - _ = _
  rw [← L.det]
  field_simp
  ring

theorem ramp_move (h : Models q ε β) (hj : 0 < (z₁-z₀)*(-j))
    (hu : ∀ t ∈ uIcc z₀ z₁, 0 < L.U q 1 (u t) (signed j t) ∧
      HasDerivAt u ((L.ramp j).rhs q t (u t)) t) :
    Moves (L.X ε β q.1) (sidePoint ε (u z₀) (signed j z₀)) (sidePoint ε (u z₁) (signed j z₁)) := by
  have hn := neg_ne_zero.mp (right_ne_zero_of_mul hj.ne')
  apply move (τ := fun t => -signed j t/L.U q 1 (u t) (signed j t)/Real.cos β)
    (A := fun t => sidePoint ε (u t) (signed j t)) (a := z₀) (b := z₁)
  · intro t ht
    have hc := (hu t ht).2.continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div_const
    apply ContinuousAt.div
    · unfold signed; fun_prop
    · unfold U P A B H signed; fun_prop
    exact (hu t ht).1.ne'
  · intro t ht
    dsimp only [signed]
    rw [← mul_div_assoc,← mul_div_assoc,← neg_mul,← mul_assoc]
    exact div_pos (div_pos (mul_pos hj (Real.exp_pos _)) (hu t ht).1) h.forward
  exact fun t ht => ramp_lift h (hu _ ht).2 (hu _ ht).1 hn

end DH5.Three.Law
end
