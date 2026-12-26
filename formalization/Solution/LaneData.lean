module

public import Solution.LaneLoad

/-! ### Quantitative data retained for the two time comparisons -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def raw (u : ℝ) (d : Shot) := free d.r d.w d.T/u^2
def amplitude (u : ℝ) (d : Shot) (g : ℝ → ℝ) (x D : ℝ) := D*(-deriv g x)/raw u d
def curvature (g : ℝ → ℝ) (x D : ℝ) := -D*bend g x

def precision (q : Data) (ω x : ℝ) := θ x*ω+offset q x

structure Estimate (q : Data) (u K ω : ℝ) (d : Shot) (g : ℝ → ℝ) (x : ℝ)
    (y : ℝ → ℝ) (D : ℝ) : Prop where
  sh : Shadow q u d.T d.r d.w ω y
  finish : Real.exp (y d.T) = K*u
  start : |y 0-x| ≤ 480*ω
  slope : deriv g x < 0
  dpos : 0 < D
  small : D ≤ ω^2
  upper : D ≤ 2*|q.p| +4*offset q x
  rel : |D-P q (y 0)| ≤ 200000*ω*P q (y 0)
  absolute : |D-P q x| ≤ 1000000*bias q ω x
  shift : |P q (y 0)-P q x| ≤ 2880*ω*offset q x
  amp : |amplitude u d g x D-(1-q.p)| ≤ 100000000*ω ∧
    |amplitude u d g x D-(1-q.p)| ≤ 100000000*precision q ω x
  curv : |curvature g x D-(1-q.p)| ≤ 100000000*ω ∧
    |curvature g x D-(1-q.p)| ≤ 100000000*precision q ω x
  under : 1.9 ≤ q.B → θ x ≤ ω → D-P q x ≤ -0.25*θ x*|q.p| +1000000*ω*offset q x

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem amp_bounds (hp : |q.p| ≤ ω) (ho : offset q (r 0) ≤ ω)
    (hd : velocity q T r w a ≤ ω^2)
    (ht : rem ω T ≤ Ew (-0.01) T) :
    let D := velocity q T r w a
    let F := D*(-deriv f (r 0))*ρ (r T)/free r w T
    |F-(1-q.p)| ≤ 100000000*ω ∧ |F-(1-q.p)| ≤ 100000000*precision q ω (r 0) := by
  intro D F
  let X := r 0
  let G := launchRatio r w b
  have hω := e.toNarrow.pos
  have hw := e.toNarrow.small.trans (by norm_num [cap] : cap ≤ 1)
  have hD : D ≤ ω := hd.trans (sq_le hω.le hw)
  have hD' : 0 < D := e.dpos
  have he : |F-(1-D*G)| ≤ ω*offset q X := e.gain_error.trans (ht.trans e.tail_le)
  have hh : |D*G| ≤ 4*ω := by
    rw [abs_mul,abs_of_pos hD']
    exact (mul_le_mul hD e.launch_bound.1 (abs_nonneg _) hω.le).trans_eq (mul_comm _ _)
  constructor
  · have hm : ω*offset q X ≤ ω :=
      mul_le_of_le_one_right hω.le (ho.trans hw)
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,hm,hω,(abs_le.mp hp).1,
      (abs_le.mp hp).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hg : |D*(G-1)| ≤ 7*θ X*ω := by
    rw [abs_mul,abs_of_pos hD',mul_comm]
    have hh : |G-1| *ω ≤ 7*θ X := e.launch_bound.2
    change D ≤ ω^2 at hd
    linarith only [mul_le_mul_of_nonneg_left hd (abs_nonneg (G-1)),mul_le_mul_of_nonneg_right hh hω.le]
  have hs : bias q ω X ≤ precision q ω X := add_le_add
    (mul_le_mul_of_nonneg_left hp (θp _).le) (mul_le_of_le_one_left (off_nn _ _) hw)
  have ha : |D-P q X| ≤ 1000000*precision q ω X :=
    (e.absolute_error hp ho).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have h₁ : θ X*ω ≤ precision q ω X := le_add_of_nonneg_right (off_nn _ _)
  have h₂ := (bias_le q ω X).trans hs
  have h₃ := P_diff q X
  have h₄ : offset q X ≤ precision q ω X := le_add_of_nonneg_left (mul_pos (θp _) hω).le
  change _ ≤ 100000000*precision q ω X
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hg).1,
    (abs_le.mp hg).2,(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp h₃).1,
    (abs_le.mp h₃).2,h₁,h₂,h₄,mul_pos (θp X) hω]

theorem curv_bounds (hj : C2 j (r 0)) (hp : |q.p| ≤ ω) (ho : offset q (r 0) ≤ ω)
    (hd : velocity q T r w a ≤ ω^2) :
    let D := velocity q T r w a
    |curvature f (r 0) D-(1-q.p)| ≤ 100000000*ω ∧
    |curvature f (r 0) D-(1-q.p)| ≤ 100000000*precision q ω (r 0) := by
  intro D
  rw [curvature,neg_mul,show -(D*bend f (r 0))-(1-q.p) = -(D*bend f (r 0)+1-q.p) by ring,abs_neg]
  have hw := e.toNarrow.pos
  have hs := e.toNarrow.small.trans (by norm_num [cap] : cap ≤ 1)
  have he := e.bend_error hj hp hd
  have ho' : offset q (r 0) ≤ precision q ω (r 0) := le_add_of_nonneg_left (mul_pos (θp _) hw).le
  have hg : ω*span q (r 0) ≤ precision q ω (r 0) := by
    change ω*(θ (r 0)+offset q (r 0)) ≤ θ (r 0)*ω+offset q (r 0)
    linarith only [mul_le_of_le_one_left (off_nn q (r 0)) hs]
  constructor
  · exact he.trans (by linarith only [mul_le_mul_of_nonneg_left e.limit hw.le,ho,hw])
  exact he.trans (by linarith only [hg,ho',mul_pos hw e.sp])

end Transfer

end DH5.Line.Lane
end
