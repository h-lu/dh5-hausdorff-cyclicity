module

public import Solution.LaneCorrect

/-! ### First derivative expressed through the free height -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def response (q : Data) (r w a b : ℝ → ℝ) (T : ℝ) :=
  1-velocity q T r w a*launchRatio r w b
def rem (ω T : ℝ) := (100000*T+2/ω)*Ew (-0.15) T

namespace Transfer
variable {q : Data} {u T t ω : ℝ} {r w j a b n f y : ℝ → ℝ}
    (e : Transfer q u T r w j a b n f ω y)
include e

theorem start_lb : u^2 ≤ ρ (r 0) := by
  have hp := e.basic.pos
  have he := Real.exp_pos (r 0)
  have hv := e.zero.near
  rw [v,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ he,tiny] at hv
  rw [ρ_eq,le_div_iff₀ (by positivity)]
  have hh : u ≤ Real.exp (r 0)/2 := by linarith only [hv,he]
  linarith only [mul_le_mul_of_nonneg_right
    (show u^2 ≤ Real.exp (r 0)/4 by nlinarith only [hp,e.basic.small,hh]) he.le,
    pow_le_pow_left₀ hp.le hh 2,sq_nonneg (Real.exp (r 0))]

theorem forcing_ratio (ht : t ∈ Icc 0 T) :
    |q.h*v (r t)/(ρ (r 0)*w 0)| ≤ (2/ω)*Ew (-0.9) T := by
  have hp := e.basic.pos
  have hw := e.zero.pos
  have hω := e.toNarrow.pos
  have hh := e.mouth.lower
  rw [← e.initial] at hh
  have hx : u*v (r t) ≤ 1 := (e.strip t ht).near.trans (by norm_num [tiny])
  have ha := mul_le_mul e.start_lb hh (half_pos hω).le (ρp _).le
  have hb := (div_le_iff₀ (pow_pos hp 3)).mp e.flat
  rw [abs_div,abs_mul,abs_of_pos (vp _),abs_of_pos (mul_pos (ρp _) hw),
    div_le_iff₀ (mul_pos (ρp _) hw)]
  apply (mul_le_mul_of_nonneg_right hb (vp _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ha
    (mul_pos (by positivity) (Ew_pos (-0.9) T)).le)
  have := Ew_pos (-0.9) T
  field_simp
  exact hx

theorem gain_error :
    |velocity q T r w a*(-deriv f (r 0))*ρ (r T)/free r w T-response q r w a b T| ≤
      rem ω T := by
  let D := velocity q T r w a
  have hh := Core.oscillation (f := gain q r w a b D) (K := 100000*Ew (-0.15) T)
    e.duration.le (by
      intro s hs
      refine ⟨_,e.gain_d hs D,?_⟩
      have h₁ := e.forcing_ratio hs
      have h₂ : |align q r w a D s| ≤ 32000*ω*Ew (-0.25) s := e.compensated hs
      have hω := e.toNarrow.pos
      have he := Ew_pos (-0.25) s
      have ht := Ew_pos (-0.9) T
      have h₃ : Real.exp s*Ew (-0.9) T*Ew (-0.25) s ≤ Ew (-0.15) T := by
        simp only [Ew,← Real.exp_add,Real.exp_le_exp]
        linarith only [hs.2]
      rw [neg_div,abs_neg,show Real.exp s*(q.h*v (r s)*align q r w a D s)/(ρ (r 0)*w 0) =
        Real.exp s*(q.h*v (r s)/(ρ (r 0)*w 0)*align q r w a D s) by ring,
        abs_mul,abs_of_pos (Real.exp_pos _),abs_mul]
      have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
      apply (mul_le_mul_of_nonneg_left h₄ (Real.exp_pos s).le).trans
      rw [show Real.exp s*(2/ω*Ew (-0.9) T*(32000*ω*Ew (-0.25) s)) =
        64000*(Real.exp s*Ew (-0.9) T*Ew (-0.25) s) by field_simp; norm_num]
      linarith only [h₃,Ew_pos (-0.15) T])
  have h₀ := e.forcing_ratio (left_mem_Icc.mpr e.duration.le)
  have h' : Ew (-0.9) T ≤ Ew (-0.15) T :=
    Real.exp_le_exp.mpr (by linarith only [e.duration])
  have hω := e.toNarrow.pos
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left h' (by positivity))
  dsimp only [D] at hh
  rw [e.gain_end,e.gain_zero] at hh
  rw [response,rem,abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp h₁).1,
    (abs_le.mp h₁).2]

end Transfer

end DH5.Line.Lane
end
