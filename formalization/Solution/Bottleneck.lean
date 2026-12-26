module

public import Solution.RampIntercept

/-! ### Resolution of the denominator near the downward vertical -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

namespace Law
variable (L : Law) (q : Param) (t r w : ℝ)

def lowDen := w+r*(L.D q t (-1) w-w)
def lowRate := w*L.V q t (-1) w/L.lowDen q t r w
def lowError := (w*L.Q q t (-1) w-L.D q t (-1) w)/L.lowDen q t r w

theorem cross_eq (he : 0 < t^2+q.2.1) :
    L.cross q t (-1) w = (t^2+q.2.1)*L.lowDen q t (q.2.1/(t^2+q.2.1)) w := by
  unfold cross lowDen
  field_simp
  ring

theorem bottom_eq (he : 0 < t^2+q.2.1) :
    L.bottom.rhs q t w = L.lowRate q t (q.2.1/(t^2+q.2.1)) w/(t^2+q.2.1) := by
  change w*L.V q t (-1) w/L.cross q t (-1) w = _
  rw [L.cross_eq _ _ _ he,lowRate,← div_mul_eq_div_div,mul_comm (t^2+q.2.1)]

theorem low_defect (he : 0 < t^2+q.2.1)
    (hd : 0 < L.lowDen q t (q.2.1/(t^2+q.2.1)) (1+t)) :
    L.bottom.rhs q t (1+t) - 1 =
      q.2.1 * L.lowError q t (q.2.1/(t^2+q.2.1)) (1+t)/(t^2+q.2.1) := by
  rw [L.bottom_eq _ _ _ he,lowRate,lowError]
  field_simp
  unfold V B lowDen
  field_simp
  ring

end Law

namespace Low
abbrev Data := Point × Param × ℝ × ℝ

def law (p : Point) : Law := ⟨p.1,p.2,0⟩
def origin : Point := (a,0)
def atScale (r : ℝ) : Data := (origin,center,0,r)
def den (p : Data) (w : ℝ) := (law p.1).lowDen p.2.1 p.2.2.1 p.2.2.2 w
def speed (p : Data) (w : ℝ) := (law p.1).lowRate p.2.1 p.2.2.1 p.2.2.2 w
def error (p : Data) (w : ℝ) := (law p.1).lowError p.2.1 p.2.2.1 p.2.2.2 w

theorem den_at (r w : ℝ) : den (atScale r) w = w := by
  simp [den,atScale,origin,law,center,Law.lowDen,Law.roots]

theorem speed_at (r w : ℝ) (hw : w ≠ 0) : speed (atScale r) w = 1-w := by
  change w*(law origin).V center 0 (-1) w / den (atScale r) w = _
  rw [den_at]
  simp [Law.V,center,Law.B]
  field_simp
  ring

theorem speed_d (r : ℝ) : HasDerivAt (speed (atScale r)) (-1) 1 :=
  ((hasDerivAt_id' 1).const_sub 1).congr_of_eventuallyEq
    ((eventually_ne_nhds one_ne_zero).mono fun w hw => speed_at r w hw)

theorem den_cont : Continuous (uncurry den) := by
  unfold uncurry den law Law.lowDen Law.D Law.P Law.Q Law.A Law.B Law.H
  fun_prop

theorem speed_reg (r : ℝ) : ContDiffAt ℝ 1 (uncurry speed) (atScale r,1) := by
  unfold uncurry speed Law.lowRate
  apply ContDiffAt.div
  · unfold law Law.V Law.Q Law.A Law.B Law.H; fun_prop
  · unfold law Law.lowDen Law.D Law.P Law.Q Law.A Law.B Law.H; fun_prop
  exact (show den (atScale r) 1 ≠ 0 by simp [den_at])

theorem error_cont (r : ℝ) : ContinuousAt (uncurry error) (atScale r,1) := by
  unfold uncurry error Law.lowError
  apply ContinuousAt.div
  · unfold law Law.D Law.P Law.Q Law.A Law.B Law.H; fun_prop
  · exact den_cont.continuousAt
  exact (show den (atScale r) 1 ≠ 0 by simp [den_at])

end Low

end DH5.Three
end
