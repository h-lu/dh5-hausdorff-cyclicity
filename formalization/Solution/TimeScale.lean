module

public import Solution.RegularSigns

/-! ### Autonomous comparison equations after scaling the launch abscissa to one -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Times

def speed (p a b x : ℝ) := p+a/x+b/x^2
def drive (p a b x : ℝ) := p*x+a+b/x

theorem speed_eq {x : ℝ} (hx : 0 < x) (p a b : ℝ) :
    speed p a b x*x = drive p a b x := by
  unfold speed drive; field_simp

structure Clock (p a b r s T : ℝ) (x : ℝ → ℝ) : Prop where
  duration : 0 < T
  start : x 0 = r
  finish : x T = s
  pos : ∀ t ∈ Icc 0 T, 0 < x t
  adv : ∀ t ∈ Icc 0 T, 0 < speed p a b (x t)
  ode : ∀ t ∈ Icc 0 T, HasDerivAt x (-drive p a b (x t)) t

variable {p a b r s T U C : ℝ} {x y : ℝ → ℝ}

namespace Clock
variable (h : Clock p a b r s T x)
include h

theorem top : 0 < speed p a b r := h.start ▸ h.adv _ (left_mem_Icc.mpr h.duration.le)

theorem log (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => Real.log (x t)) (-speed p a b (x t)) t := by
  have hp := h.pos _ ht
  convert! (h.ode _ ht).log hp.ne' using 1
  rw [← speed_eq hp,← neg_mul,mul_div_cancel_right₀ _ hp.ne']

theorem monotone {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ T) (htu : t ≤ u) : x u ≤ x t := by
  apply Core.dec htu
  intro v hv
  have h' : v ∈ Icc 0 T := ⟨ht.trans hv.1,hv.2.trans hu⟩
  exact ⟨_,h.ode _ h',by rw [← speed_eq (h.pos _ h')]; exact neg_nonpos.mpr (mul_pos (h.adv _ h') (h.pos _ h')).le⟩

theorem high (t : ℝ) (ht : t ∈ Icc 0 T) : x t ≤ r :=
  (h.monotone le_rfl ht.2 ht.1).trans_eq h.start

theorem at_value {z : ℝ} (hz : z ∈ Icc s r) :
    ∃ t ∈ Icc 0 T, x t = z := by
  exact intermediate_value_Icc' h.duration.le
    (show ContinuousOn x (Icc 0 T) from fun _ ht =>
      (h.ode _ ht).continuousAt.continuousWithinAt)
    (by rwa [h.finish,h.start])

end Clock

structure Comparison (p a b r s T U C : ℝ) (x y : ℝ → ℝ) : Prop where
  left : Clock p (-a) b r s T x
  right : Clock p a b 1 s U y
  low : -1.2*b ≤ a
  bpos : 0 < b
  small_b : b ≤ 1/10000
  small_p : p ≤ 1/10000
  large : 1000000000 ≤ r
  early : s ≤ 1/2
  short : p*s^2 < b
  cost : 1 ≤ C
  far : 1000000000*(C+1) ≤ Real.log r
  ratio : speed p (-a) b r ≤ 5*speed p a b 1
  time : T-U ≤ C+2*Real.log r+Real.log (2*speed p a b 1/speed p (-a) b r)

namespace Comparison
variable (e : Comparison p a b r s T U C x y)
include e

theorem R : 0 < r := by linarith only [e.large]
theorem S : 0 < s := e.right.finish ▸ e.right.pos _ (right_mem_Icc.mpr e.right.duration.le)
theorem far' : 0 < Real.log r := by linarith only [e.far,e.cost]
theorem top : 0 < p+a+b := by simpa [speed] using e.right.top
theorem control : a ≤ p+b := by
  obtain ⟨t,ht,hh⟩ := e.left.at_value (show (1:ℝ) ∈ Icc s r by
    constructor <;> linarith only [e.early,e.large])
  have hv := e.left.adv _ ht
  simp [hh,speed] at hv
  linarith only [hv]

end Comparison

end DH5.Line.Times
end
