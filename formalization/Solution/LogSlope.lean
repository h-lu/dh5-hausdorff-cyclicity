module

public import Solution.SlopeFrame

/-! ### The left passage in the logarithm of reciprocal abscissa -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.LogSlope

open Chart Scalar

def gap (p : Params) (s v : ℝ) := M p s*v-G p s
def rise (p : Params) (s v : ℝ) := P p s-m₁ p s*v
def rhs (p : Params) (s z : ℝ) := rise p s (Real.exp z)/gap p s (Real.exp z)
def first (p : Params) (s z : ℝ) := -H p s*Real.exp z/gap p s (Real.exp z)^2
def second (p : Params) (s z : ℝ) :=
  first p s z * (1-2*M p s*Real.exp z/gap p s (Real.exp z))

def point (s z : ℝ) := Chart.point s (-Real.exp z)
def rate (p : Params) (s z : ℝ) := Real.exp z / gap p s (Real.exp z)
def domain (p : Params) := {z : Point | 0 < gap p z.1 (Real.exp z.2)}
def value (C : Orbit) (s : ℝ) := Real.log (V C s)

variable {p : Params} {C : Orbit} {s z : ℝ}

theorem gap_pos (h : marked (normalField p) 0 C) (s : ℝ) :
    0 < gap p s (V C s) := Infinity.backward_pos h _

theorem coeff (p : Params) (s v : ℝ) :
    m₁ p s * gap p s v + rise p s v * M p s = H p s := by
  unfold gap rise H m₁; ring

theorem d_gap (p : Params) (s z : ℝ) :
    HasDerivAt (fun r => gap p s (Real.exp r)) (M p s * Real.exp z) z :=
  ((Real.hasDerivAt_exp z).const_mul _).sub_const _

theorem d_rhs (hg : 0 < gap p s (Real.exp z)) :
    HasDerivAt (rhs p s) (first p s z) z := by
  have hr : HasDerivAt (fun r => rise p s (Real.exp r)) (-(m₁ p s * Real.exp z)) z :=
    ((Real.hasDerivAt_exp z).const_mul _).const_sub _
  convert! hr.fun_div (d_gap p s z) hg.ne' using 1
  rw [first,← coeff p s (Real.exp z)]
  ring

theorem d_first (hg : 0 < gap p s (Real.exp z)) :
    HasDerivAt (first p s) (second p s z) z := by
  convert! ((Real.hasDerivAt_exp z).const_mul (-H p s)).fun_div ((d_gap p s z).pow 2)
    (pow_ne_zero _ hg.ne') using 1
  simp only [second,first,Pi.pow_apply]; field_simp; ring

theorem frame (p : Params) : Frame (normalField p) (rhs p) (rate p) point (domain p) := by
  constructor
  · exact isOpen_lt continuous_const (by unfold gap M G; fun_prop)
  · apply ContinuousOn.div (by fun_prop) _ (fun _ h => ne_of_gt h)
    unfold gap M G; fun_prop
  intro z t ht hd
  have hg : 0 < gap p t (Real.exp (z t)) := ht
  apply derive_point (u := fun r => -Real.exp (z r)) (s := fun s => s)
    (neg_ne_zero.mpr (Real.exp_pos _).ne')
  · have he : den p t (-Real.exp (z t)) = -gap p t (Real.exp (z t)) := by
      unfold den gap; ring
    simp only [he,rate,mul_neg,div_mul_cancel₀ _ hg.ne',neg_div_neg_eq,
      div_self (Real.exp_pos _).ne']
    exact hasDerivAt_id' t
  convert! hd.exp.neg using 1
  rw [rate,num,rhs,rise]; ring

theorem regular (p : Params) :
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (rhs p)) (domain p) := by
  apply ContDiffOn.div _ _ (fun _ h => ne_of_gt h) <;>
    simp only [rise,gap,m₁,M,G,P] <;> fun_prop

theorem exp_value (h : inside C 0) (s : ℝ) : Real.exp (value C s) = V C s :=
  Real.exp_log (pos_V h _)

theorem ode (h : marked (normalField p) 0 C) (s : ℝ) :
    HasDerivAt (value C) (rhs p s (value C s)) s := by
  have hp := pos_V h.2 s
  convert! (deriv_V h s).log hp.ne' using 1
  rw [rhs,exp_value h.2,rise,gap,rhs_eq]; field_simp

theorem act (h : marked (normalField p) 0 C) {a b : ℝ} (hab : a < b) :
    Effect (normalField p) point a b (value C) (fun s => first p s (value C s))
      (fun s => second p s (value C s)) (transfer (rhs p) a b) := by
  have h₁ (t) : 0 < gap p t (Real.exp (value C t)) := by
    rw [exp_value h.2]; exact gap_pos h _
  have h₂ : Trace (domain p) (rhs p) (min a b) (max a b) (value C) :=
    fun t _ => ⟨h₁ t,ode h t⟩
  refine effects (frame p) (regular p) h₂
    (fun t _ => mul_pos (sub_pos.mpr hab) (div_pos (Real.exp_pos _) (h₁ t))) ?_
    (fun t _ => d_first (h₁ t))
  exact fun t _ => ((d_gap p t _).continuousAt.eventually (lt_mem_nhds (h₁ t))).mono
    fun _ hz => d_rhs hz

end DH5.LogSlope
end
