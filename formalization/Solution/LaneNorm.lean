module

public import Solution.LaneVar

/-! ### Growth of the linearized equation with a weighted norm -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

theorem gronwall {x y : ℝ} {g U : ℝ → ℝ} (hxy : x ≤ y)
    (h : ∀ t ∈ Icc x y, ∃ d v, HasDerivAt g d t ∧ HasDerivAt U v t ∧ d ≤ v*g t) :
    g y ≤ g x*Real.exp (U y-U x) := by
  have hg : g y * Real.exp (-U y) ≤ g x * Real.exp (-U x) := by
    apply Core.dec (f := fun t => g t * Real.exp (-U t)) hxy
    intro t ht
    obtain ⟨d,v,hd,hv,hh⟩ := h t ht
    refine ⟨_,hd.mul hv.neg.exp,?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-U t)).le]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-U y))
  rwa [mul_assoc,← Real.exp_add,show U y-U x + -U y = -U x by ring]

def norm₂ (J : ℝ) (a b : ℝ → ℝ) (t : ℝ) := a t^2+J^2*b t^2

variable {q : Data} {r w u J D : ℝ}

theorem Strip.energy (e : Strip q u tiny r w) (hJ : 1 ≤ J) (hD : err q r w ≤ D)
    (a b : ℝ) :
    2*a*(-Vr q r w*a - Vw q r w*b)+J^2*(2*b*(Wr q r w*a+Ww q r w*b)) ≤
      (11/J+(20+4*J)*D)*(a^2+J^2*b^2) := by
  have hp := zero_lt_one.trans_le hJ
  have h₀ : 0 ≤ D := (by have := e.pos; unfold err; positivity : 0 ≤ err q r w).trans hD
  let N := a^2+J^2*b^2
  have hn : 0 ≤ N := by unfold N; positivity
  have h₁ : 2*J*|a*b| ≤ N := by
    rcases le_total 0 (a*b) with hh|hh
    · rw [abs_of_nonneg hh]; unfold N; linarith only [sq_nonneg (a-J*b)]
    rw [abs_of_nonpos hh]; unfold N; linarith only [sq_nonneg (a+J*b)]
  have h₂ : -2*Vw q r w*(a*b) ≤ 11/J*N := by
    have he := mul_le_mul_of_nonneg_right e.width.1 (abs_nonneg (a*b))
    rw [← abs_mul] at he
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [h₁,mul_le_mul_of_nonneg_left ((neg_le_abs _).trans he) hp.le]
  have h₃ : 2*J^2*Wr q r w*(a*b) ≤ 4*J*D*N := by
    have he := mul_le_mul_of_nonneg_right (e.transport.2.2.2.trans
      (mul_le_mul_of_nonneg_left hD (by norm_num))) (abs_nonneg (a*b))
    rw [← abs_mul] at he
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans he) (sq_nonneg J),
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hp.le h₀)]
  have h₄ : -Vr q r w ≤ 10*D :=
    (neg_le_abs _).trans (e.transport.2.1.trans (by linarith only [hD]))
  have h₅ : Ww q r w ≤ 0 := by
    have hh := (le_abs_self _).trans e.jac.1
    unfold tiny at hh; linarith only [hh]
  unfold N at h₂ h₃
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ (sq_nonneg a),
    mul_nonneg h₀ (mul_nonneg (sq_nonneg J) (sq_nonneg b)),
    mul_nonpos_of_nonpos_of_nonneg h₅ (mul_nonneg (sq_nonneg J) (sq_nonneg b))]

section
variable {q : Data} {u T t : ℝ} {r w j a b n f : ℝ → ℝ}
variable {U : ℝ → ℝ} (e : Jacobi q u T r w j a b n f)
include e

theorem Jacobi.energy (hJ : 1 ≤ J) (hh : Budget q T r w U) (ht : t ∈ Icc 0 T) :
    norm₂ J a b t ≤ norm₂ J a b 0 *
      Real.exp (11/J*T+(20+4*J)*(U T-U 0)) := by
  let F := fun s => 11/J*s+(20+4*J)*U s
  have hx : norm₂ J a b t ≤ norm₂ J a b 0 * Real.exp (F t-F 0) := by
    apply gronwall ht.1
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    obtain ⟨d,hd,hv⟩ := hh _ hs'
    refine ⟨_,_,((e.da hs').fun_pow 2).add (((e.db hs').fun_pow 2).const_mul (J^2)),
      ((hasDerivAt_id' s).const_mul (11/J)).add (hd.const_mul (20+4*J)),?_⟩
    simpa only [Nat.cast_ofNat,show 2-1 = (1:ℕ) by decide,pow_one,mul_one,norm₂] using
      (e.strip _ hs').energy hJ hv (a s) (b s)
  have hp := zero_lt_one.trans_le hJ
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold norm₂; positivity)
  rw [Real.exp_le_exp]
  unfold F
  linarith only [mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ 11/J),
    mul_le_mul_of_nonneg_left (hh.inc e.toFlight ht) (by positivity : 0 ≤ 20+4*J)]

end

end DH5.Line.Lane
end
