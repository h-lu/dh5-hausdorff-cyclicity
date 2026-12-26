module

public import Solution.LowClock

/-! ### Secant, bias and tilt bounds in the lower speed equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {κ δ M ε t w x y a b c d : ℝ} {q : Param} {u : ℝ → ℝ}

theorem LowPath.ode (h : L.LowPath δ q a b x u) (ht : t ∈ Icc a b) :
    HasDerivAt u (L.bottom.rhs q t (u t)) t := (((System.path_iff h.order).mp h.path).2 _ ht).2

theorem LowPath.start (h : L.LowPath δ q a b x u) : u a = x := h.path.1

namespace LowZone
variable (h : L.LowZone κ δ M ε q)
include h

theorem positive : 0 < M := one_pos.trans h.large

theorem total (t : ℝ) : 0 < t^2+ε^2 := by have := h.pos; positivity

theorem speed (t w : ℝ) :
    L.bottom.rhs q t w = L.lowRate q t (ε^2/(t^2+ε^2)) w/(t^2+ε^2) := by
  rw [L.bottom_eq _ _ _ (by rw [h.sq]; exact h.total t),h.sq]

theorem secant (ht : |t| ≤ δ) (hx : |x-1| ≤ δ) (hy : |y-1| ≤ δ) :
    ∃ α ∈ Icc (-κ/(t^2+ε^2)) (-(1/2)/(t^2+ε^2)),
      L.bottom.rhs q t y-L.bottom.rhs q t x = α*(y-x) := by
  obtain ⟨d,hd,hh⟩ := slope_of_bounds (f := L.lowRate q t (ε^2/(t^2+ε^2))) (x := x)
    (y := y) (fun s hs => (h.test_at ht (abs_between hx hy hs)).2.1)
  have he := (h.total t).le
  refine ⟨_,⟨div_le_div_of_nonneg_right hd.1 he,div_le_div_of_nonneg_right hd.2 he⟩,?_⟩
  rw [h.speed,h.speed,← sub_div,hh,div_mul_eq_mul_div]

theorem defect (ht : |t| ≤ δ) :
    |L.bottom.rhs q t (1+t)-1| ≤ M*ε^2/(t^2+ε^2) := by
  have hw : |1+t-1| ≤ δ := by simpa
  rw [L.low_defect _ _ (by rw [h.sq]; exact h.total t) (h.pos_den ht hw),h.sq,
    abs_div,abs_of_pos (h.total t),abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm M]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.test_at ht hw).2.2.1 (sq_nonneg _)) (h.total t).le

theorem flat : L.LowZone κ δ M ε (q.1,q.2.1,0) :=
  ⟨h.toLowBound,Close.flat h.close,h.pos,h.sq,h.fit⟩

theorem tilt (ht : |t| ≤ δ) (hw : |w-1| ≤ δ) :
    |L.bottom.rhs q t w-L.bottom.rhs (q.1,q.2.1,0) t w| ≤ M*|q.2.2|/(t^2+ε^2) := by
  rw [h.speed,h.flat.speed,← sub_div,abs_div,abs_of_pos (h.total t)]
  exact div_le_div_of_nonneg_right (h.test_at ht hw).2.2.2 (h.total t).le

end LowZone

end DH5.Three.Law
end
