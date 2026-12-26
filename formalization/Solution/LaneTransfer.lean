module

public import Solution.LaneShadow

/-! ### Logarithmic sensitivity of the projected velocity -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

structure Transfer (q : Data) (u T : ℝ) (r w j a b n f : ℝ → ℝ) (ω : ℝ) (Y : ℝ → ℝ) : Prop
    extends Jacobi q u T r w j a b n f, Shadow q u T r w ω Y where
  mouth : Mouth q j (r 0) ω
  tilt : |b 0| ≤ 3*θ (r 0)
  curve0 : |dd j (r 0)| ≤ 5*θ (r 0)
  excess : Ew (-0.01) T ≤ V q (r T) (w T)
  end_slope : -deriv f (r 0) ≤ Ew (-0.9) T

def velocity (q : Data) (T : ℝ) (r w a : ℝ → ℝ) := V q (r T) (w T)/a T
def residue (q : Data) (a b y : ℝ → ℝ) (t : ℝ) :=
  Real.log (P q (y t))-Real.log (a t)+q.B*b 0*Ew (-1) t

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem bs : |b 0| ≤ ω := by rw [e.y₀]; exact e.mouth.slope
theorem bt : |b 0| ≤ tiny := e.bs.trans e.mouth.small
theorem ap (ht : t ∈ Icc 0 T) : 0 < a t := e.toJacobi.positive e.bt ht
theorem pp (ht : t ∈ Icc 0 T) : 0 < P q (y t) := e.toShadow.positive ht
theorem dpos : 0 < velocity q T r w a :=
  div_pos e.last (e.ap (right_mem_Icc.mpr e.duration.le))

theorem step (ht : t ∈ Icc 0 T) :
    ∃ d, HasDerivAt (residue q a b y) d t ∧
      Env t d (7000*ω*span q (r 0)+0.088*|b 0|) (-0.2) := by
  let X := r t
  let h := w t
  let m := b 0*Ew (-1) t
  have hs := e.strip _ ht
  have h₁ := (e.radial_err ht).rate ht.1 (by norm_num : (-0.79:ℝ) ≤ -0.2)
  have h₂ := (e.pdiff ht).2
  have h₃ := ((e.correction e.bt e.toNarrow ht).cmul hs.width.1).rate ht.1
    (by norm_num : (-0.5:ℝ) ≤ -0.2)
  have h₄ : Env t ((Vw q X h-q.B)*m) (5*θ (r 0)*ω+4*(3*ω)*(3*θ (r 0))) (-0.2) := by
    have h₀ : Env t m ω (-1) := by
      unfold m
      rw [Env,abs_mul,abs_of_pos (Ew_pos _ _)]
      exact mul_le_mul_of_nonneg_right e.bs (Ew_pos _ _).le
    have h₀' : Env t m (3*θ (r 0)) (-1) := by
      unfold m
      rw [Env,abs_mul,abs_of_pos (Ew_pos _ _)]
      exact mul_le_mul_of_nonneg_right e.tilt (Ew_pos _ _).le
    have ha := (((e.angle ht).scale (by norm_num : (0:ℝ) ≤ 5)).mul h₀).rate ht.1
      (by norm_num : (0.001:ℝ)+ -1 ≤ -0.2)
    have hb := (((e.toNarrow.height ht).scale (by norm_num : (0:ℝ) ≤ 4)).mul h₀').rate ht.1
      (by norm_num : (-0.8:ℝ)+ -1 ≤ -0.2)
    rw [Env,abs_mul,add_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hs.vw_err (abs_nonneg _))
    rw [add_mul,← abs_of_pos (mul_pos (by norm_num : (0:ℝ)<5) (θp _)),
      ← abs_of_pos (mul_pos (by norm_num : (0:ℝ)<4) hs.pos),← abs_mul,← abs_mul]
    exact add_le_add ha hb
  have ha := ((h₁.sub h₂).add h₃).add h₄
  refine ⟨_,((e.toShadow.log_d ht).sub (e.toJacobi.log_d e.bt ht)).add
    ((Ew_d (-1) t).const_mul (q.B*b 0)),?_⟩
  convert! ha.raise (B := 7000*ω*span q (r 0)+0.088*|b 0|) (by
    change _ ≤ 7000*ω*(θ (r 0)+offset q (r 0))+0.088*|b 0|
    change 27*ω*θ (r 0)+5760*ω*offset q (r 0)+11*(72*ω*(θ (r 0)+offset q (r 0))+
      0.008*|b 0|)+(5*θ (r 0)*ω+4*(3*ω)*(3*θ (r 0))) ≤ _
    linarith only [mul_pos e.toNarrow.pos (θp (r 0)),
      mul_nonneg e.toNarrow.pos.le ((sq_nonneg _).trans e.lower)]) using 1
  unfold X h m; ring

theorem integral :
    |residue q a b y T-residue q a b y 0| ≤ 35000*ω*span q (r 0)+0.44*|b 0| := by
  have hp := e.sp
  have hh := e.toNarrow.pos
  have h := (area (left_mem_Icc.mpr e.duration.le) (show (0:ℝ) < 0.2 by norm_num)
    (by positivity) (fun _ ht => e.step ht)).at_zero
  exact h.trans_eq (by ring)

end Transfer

end DH5.Line.Lane
end
