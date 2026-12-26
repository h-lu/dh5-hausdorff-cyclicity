module

public import Solution.LaneNarrow
public import Solution.LaneCone

/-! ### A terminal projection onto the autonomous drift -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {q : Data} {x y : ℝ}

theorem local_v (hh : |y-x| ≤ 1/10) :
    v y ≤ 2*v x ∧ |v y-v x| ≤ 2*v x*|y-x| := by
  have he : Real.exp (x-y) ≤ 2 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-(x-y)))
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    linarith only [Real.add_one_le_exp (-(x-y)),(abs_le.mp hh).1]
  have hp := vp x
  have hz : v y = v x*Real.exp (x-y) := by
    rw [v,v,← Real.exp_add,show -x+(x-y) = -y by ring]
  rw [hz]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he hp.le]
  rw [abs_le]
  have hx := Real.add_one_le_exp (x-y)
  have hy := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(x-y))) (Real.exp_pos (x-y)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hy
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx hp.le,
      mul_le_mul_of_nonneg_left (le_abs_self (y-x)) hp.le,mul_nonneg hp.le (abs_nonneg (y-x))]
  have hb := neg_le_abs (y-x)
  linarith only [mul_le_mul_of_nonneg_left hy hp.le,
    mul_le_mul_of_nonneg_left hb (mul_pos hp (Real.exp_pos (x-y))).le,
    mul_le_mul_of_nonneg_right he (mul_nonneg hp.le (abs_nonneg (y-x)))]

theorem drift_diff (q : Data) (hh : |y-x| ≤ 1/10) :
    |P q y-P q x| ≤ 6*offset q x*|y-x| ∧
    |P₁ q y-P₁ q x| ≤ 12*offset q x*|y-x| := by
  obtain ⟨h₁,h₂⟩ := local_v hh
  have hp := vp x
  have hw : |v y^2-v x^2| ≤ 6*v x^2*|y-x| := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos (vp y) hp)]
    linarith only [mul_le_mul (by linarith only [h₁] : v y+v x ≤ 3*v x)
      h₂ (abs_nonneg _) (by positivity)]
  have ha := mul_le_mul_of_nonneg_left h₂ (abs_nonneg q.d)
  have hb := mul_le_mul_of_nonneg_left hw (abs_nonneg q.j)
  rw [← abs_mul,mul_sub] at ha hb
  simp only [offset,abs_mul,abs_of_pos hp,abs_of_nonneg (sq_nonneg (v x)),P,P₁,abs_le]
  constructor <;> constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2,mul_nonneg
      (mul_nonneg (abs_nonneg q.d) hp.le) (abs_nonneg (y-x))]

structure Projected (q : Data) (T : ℝ) (r y : ℝ → ℝ) (ω : ℝ) : Prop where
  finish : y T = r T
  close : ∀ t ∈ Icc 0 T, Env t (y t-r t) (480*ω) (-0.25)
  ode : ∀ t ∈ Icc 0 T, HasDerivAt y (-P q (y t)) t

namespace Narrow
variable {q : Data} {u T t ω : ℝ} {r w : ℝ → ℝ} (e : Narrow q u T r w ω)
include e

theorem offset_le (ht : t ∈ Icc 0 T) : offset q (r t) ≤ 2*tiny := by
  have hh := e.basic.pieces (r t)
  have hu := (e.strip _ ht).near
  unfold offset
  linarith only [hh.1,hh.2.1,hu,sq_le (mul_pos e.basic.pos (vp (r t))).le
    (hu.trans (by norm_num [tiny]))]

theorem tube (ht : t ∈ Icc 0 T) {x : ℝ}
    (hx : |x-r t| ≤ Track.decay (16*(30*ω)) t) :
    |-V q (r t) (w t)- -P q x| ≤ Track.decay (30*ω) t + |x-r t|/8 := by
  have hb : |x-r t| ≤ 1/10 := by
    have hp := e.pos
    exact (hx.trans (Track.decay_le (by positivity) ht.1)).trans
      (by have := e.small; unfold cap at this; linarith)
  have hl := (drift_diff q hb).1
  have hd : |P q x-P q (r t)| ≤ |x-r t|/8 := by
    have hv := e.offset_le ht
    unfold tiny at hv
    linarith only [hl,mul_le_mul_of_nonneg_right hv (abs_nonneg (x-r t)),abs_nonneg (x-r t)]
  have h := e.strip t ht
  have hw := ((e.height ht).rate ht.1 (by norm_num : (-0.8:ℝ) ≤ -0.25)).le
  rw [V,Track.decay,show -t/4 = -0.25*t by ring,← Ew,abs_le]
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,
    (abs_le.mp h.linear.1).1,(abs_le.mp h.linear.1).2,
    (abs_le.mp h.quadratic.1).1,(abs_le.mp h.quadratic.1).2,hw,
    mul_pos e.pos (Ew_pos (-0.25) t)]

theorem project : ∃ y, Projected q T r y ω := by
  have hp := e.pos
  have h : Track.Tracking r (fun t => -V q (r t) (w t)) (fun z => -P q z) T (30*ω) :=
    ⟨e.duration.le,by positivity,fun _ ht => e.dr ht,
      fun _ _ _ _ => by unfold P v; fun_prop,fun _ ht _ hh => e.tube ht hh⟩
  obtain ⟨y,hy,hh⟩ := h.project
  refine ⟨y,hy,?_,fun t ht => (hh t ht).2⟩
  intro t ht
  have hd := (hh t ht).1
  rwa [Track.decay,show -t/4 = -0.25*t by ring,show 16*(30*ω) = 480*ω by ring] at hd

end Narrow

end DH5.Line.Lane
end
