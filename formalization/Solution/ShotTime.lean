module

public import Solution.ShotClock

/-! ### Increasing slope and lower direction give positive time on the finite passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {q : Param} {ε β t z₀ z₁ : ℝ} {u : ℝ → ℝ}

theorem low_lift (h : Models q ε β) (hd : HasDerivAt u (L.bottom.rhs q t (u t)) t)
    (hu : 0 < u t) (hp : 0 < L.cross q t (-1) (u t)) :
    HasDerivAt (fun r => lowPoint ε r (u r))
      ((u t/L.cross q t (-1) (u t)/Real.cos β) •
        (L.X ε β q.1).eval (lowPoint ε t (u t))) t := by
  change HasDerivAt u (u t*L.V q t (-1) (u t)/L.cross q t (-1) (u t)) t at hd
  apply L.lift h (hasDerivAt_id' t) (hasDerivAt_const t (-1:ℝ)) hd hu.ne'
  · field_simp
    rw [← L.det]
    ring
  field_simp
  ring

theorem low_move (h : Models q ε β) (hz : z₀ < z₁)
    (hu : ∀ t ∈ Icc z₀ z₁, (0 < u t ∧ 0 < L.cross q t (-1) (u t)) ∧
      HasDerivAt u (L.bottom.rhs q t (u t)) t) :
    Moves (L.X ε β q.1) (lowPoint ε z₀ (u z₀)) (lowPoint ε z₁ (u z₁)) := by
  apply move (τ := fun t => u t/L.cross q t (-1) (u t)/Real.cos β)
    (A := fun t => lowPoint ε t (u t)) (a := z₀) (b := z₁)
  · rw [uIcc_of_le hz.le]
    intro t ht
    have hc := (hu t ht).2.continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div_const
    apply ContinuousAt.div hc
    · unfold cross D P Q A B H; fun_prop
    exact (hu t ht).1.2.ne'
  · rw [uIcc_of_le hz.le]
    exact fun t ht => mul_pos (sub_pos.mpr hz) (div_pos
      (div_pos (hu t ht).1.1 (hu t ht).1.2) h.forward)
  rw [uIcc_of_le hz.le]
  exact fun t ht => low_lift h (hu _ ht).2 (hu _ ht).1.1 (hu _ ht).1.2

theorem reg_lift (h : Models q ε β) (hd : HasDerivAt u (L.regular.rhs q t (u t)) t)
    (hp : 0 < u t*L.cross q 1 t (u t)) :
    HasDerivAt (fun r => sidePoint ε r (u r))
      ((u t/L.cross q 1 t (u t)/Real.cos β) •
        (L.X ε β q.1).eval (sidePoint ε t (u t))) t := by
  have hu := left_ne_zero_of_mul hp.ne'
  have hn := right_ne_zero_of_mul hp.ne'
  change HasDerivAt u (-(u t*L.U q 1 t (u t))/L.cross q 1 t (u t)) t at hd
  apply L.lift h (hasDerivAt_const t (1:ℝ)) (hasDerivAt_id' t) hd hu
  · field_simp; ring
  field_simp
  rw [← L.det]
  ring

theorem reg_move (h : Models q ε β) (hz : z₀ < z₁)
    (hu : ∀ t ∈ Icc z₀ z₁, 0 < u t*L.cross q 1 t (u t) ∧
      HasDerivAt u (L.regular.rhs q t (u t)) t) :
    Moves (L.X ε β q.1) (sidePoint ε z₀ (u z₀)) (sidePoint ε z₁ (u z₁)) := by
  apply move (τ := fun t => u t/L.cross q 1 t (u t)/Real.cos β)
    (A := fun t => sidePoint ε t (u t)) (a := z₀) (b := z₁)
  · rw [uIcc_of_le hz.le]
    intro t ht
    have hc := (hu t ht).2.continuousAt
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div_const
    apply ContinuousAt.div hc
    · unfold cross D P Q A B H; fun_prop
    exact right_ne_zero_of_mul (hu t ht).1.ne'
  · rw [uIcc_of_le hz.le]
    intro t ht
    refine mul_pos (sub_pos.mpr hz) (div_pos ?_ h.forward)
    rw [div_eq_mul_inv]
    rcases mul_pos_iff.mp (hu t ht).1 with hi|hi
    · exact mul_pos hi.1 (inv_pos.mpr hi.2)
    exact mul_pos_of_neg_of_neg hi.1 (inv_lt_zero.mpr hi.2)
  rw [uIcc_of_le hz.le]
  exact fun t ht => reg_lift h (hu _ ht).2 (hu _ ht).1

end DH5.Three.Law
end
