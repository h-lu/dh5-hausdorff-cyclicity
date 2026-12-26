module

public import Solution.ExitStrip

/-! ### Moving backwards from a fixed height in logarithmic slope -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Left

open Chart Infinity Scalar
open Upper (height height_pos)
open LogSlope (rise value)

def A (p : Params) (a z x : ℝ) :=
  -LogSlope.gap p (Real.exp x) (height a z)/(Real.exp x * rise p (Real.exp x) (height a z))

def B (p : Params) (x : ℝ) := G p (Real.exp x) / (Real.exp x * P p (Real.exp x))
def σ (p : Params) (a z x : ℝ) := height a z/rise p (Real.exp x) (height a z)
def Z (a z x : ℝ) := point (Real.exp x) (-height a z)
def domain (p : Params) (a : ℝ) :=
  {u : Point | 0 < rise p (Real.exp u.2) (height a u.1)}
def start (a x : ℝ) := point (Real.exp x) (-a)
def T (C : Orbit) (t s : ℝ) := value C s - value C t
def offset (a z x : ℝ) := height a z / (Real.exp x)^2

variable {p : Params} {C : Orbit} {a t s w : ℝ}

theorem regular (p : Params) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (A p a)) (domain p a) := by
  apply ContDiffOn.div _ _ (fun x hx => mul_ne_zero (Real.exp_pos _).ne'
    (ne_of_gt (show 0 < rise p (Real.exp x.2) (height a x.1) from hx))) <;>
    simp only [LogSlope.gap,rise,m₁,M,P,G,height] <;> fun_prop

theorem frame (p : Params) (ha : 0 < a) :
    Frame ((-1:ℝ) • normalField p) (A p a) (σ p a) (Z a) (domain p a) := by
  constructor
  · exact isOpen_lt continuous_const (by unfold rise m₁ P height; fun_prop)
  · apply ContinuousOn.div _ _ (fun x hx =>
      ne_of_gt (show 0 < rise p (Real.exp x.2) (height a x.1) from hx)) <;>
      simp only [rise,m₁,P,height] <;> fun_prop
  intro x r ht hd
  have hw := height_pos ha r
  have hf : 0 < rise p (Real.exp (x r)) (height a r) := ht
  have hs := Real.exp_pos (x r)
  rw [QuadField.eval_smul,← mul_smul,mul_neg_one]
  apply derive_point (u := fun z => -height a z) (s := fun z => Real.exp (x z))
    (neg_ne_zero.mpr hw.ne')
  · convert! hd.exp using 1
    rw [σ,A]; field_simp
    unfold den LogSlope.gap; ring
  convert! (((hasDerivAt_id' r).neg.exp.const_mul a).neg) using 1
  rw [σ,num,show m₁ p (Real.exp (x r)) * -height a r + P p (Real.exp (x r)) =
    rise p (Real.exp (x r)) (height a r) by unfold rise; ring]
  rw [neg_neg,div_mul_cancel₀ _ hf.ne']
  simp [height]

structure Arc (p : Params) (C : Orbit) (t s : ℝ) (x : ℝ → ℝ) : Prop where
  duration : 0 < T C t s
  initial : x 0 = Real.log s
  terminal : x (T C t s) = Real.log t
  data : ∀ z ∈ Icc 0 (T C t s),
    Real.exp (x z) ∈ Icc t s ∧ (z,x z) ∈ domain p (V C s) ∧
    A p (V C s) z (x z) ∈ Ioo (-1/4:ℝ) 0 ∧ HasDerivAt x (A p (V C s) z (x z)) z

end DH5.Left
end
