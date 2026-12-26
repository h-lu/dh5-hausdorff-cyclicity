module

public import Solution.RegularTime

/-! ### Terminal heights and negligible terms from the central passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

def budget (q : Data) (ω x : ℝ) := min ω (precision q ω x)
abbrev tol (p : ℕ → Params) (c x : ℕ → ℝ) (M : ℝ) (i : ℕ) :=
  budget (cfg p c 1 i) M⁻¹ (x i)

variable {p : Params} {c σ K x ω D : ℝ} {Γ : Orbit} {j g y : ℝ → ℝ} {d : Shot}

theorem sign_height (h : Slide p c σ K Γ j x d g) (hc : Core.At p c Γ (σ*K)) :
    let R := raw (unit p c) d
    let z := Core.graph p c Γ (σ*K)
    (0 ≤ (coeff p c σ).h → R ≤ z) ∧ ((coeff p c σ).h ≤ 0 → z ≤ R) := by
  have hp := h.flight.feed (right_mem_Icc.mpr h.arc.duration.le)
  simp only [h.floor hc,Shot.Z,h.flight.height_eq (right_mem_Icc.mpr h.arc.duration.le),raw]
  exact ⟨fun he => div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg he hp.1)) (sq_nonneg _),
    fun he => div_le_div_of_nonneg_right
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg he hp.1)) (sq_nonneg _)⟩

theorem terminal (h : Slide p c σ K Γ j x d g) (hc : Core.At p c Γ (σ*K))
    (he : Estimate (coeff p c σ) (unit p c) K ω d g x y D) :
    Core.graph p c Γ (σ*K) ≤ K^2*(3*ω*Ew (-0.8) d.T) := by
  have ht := right_mem_Icc.mpr h.arc.duration.le
  have hf : factor (unit p c) d ≤ K^2 := by
    rw [h.factor_eq]
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (mul_pos h.pos h.scale.pos).le)
  rw [h.floor hc,Shot.Z,mul_div_right_comm]
  exact mul_le_mul hf (he.sh.toNarrow.height ht).le (h.flight.strip _ ht).pos.le (sq_nonneg _)

section
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}
    {y Y : ℕ → ℝ → ℝ} {D E : ℕ → ℝ}
variable (e : Complete l p c Γ z k K M B j x d t f g u y Y D E)
include e

theorem Complete.tolerance :
    ∀ᶠ i in l, 0 < tol p c x M i ∧ tol p c x M i ≤ M⁻¹ ∧
      Ew (-0.01) (t i).T ≤ tol p c x M i ∧ Ew (-0.01) (d i).T ≤ tol p c x M i := by
  filter_upwards [e.neg,e.pos,e.start,e.separation.eventually (eventually_ge_atTop 0)]
    with i hi hj hs hh
  have hl := hi.sh.tail
  have hr := hj.sh.tail
  have hg : v ((d i).r 0) ≤ v ((t i).r 0) :=
    Real.exp_le_exp.mpr (neg_le_neg (sub_nonneg.mp hh))
  have hg' := pow_le_pow_left₀ (mul_pos hi.sh.basic.pos (vp ((d i).r 0))).le
    (mul_le_mul_of_nonneg_left hg hi.sh.basic.pos.le) 2
  have ha : (scale p c i*v ((t i).r 0))^2 ≤ 1 :=
    pow_le_one₀ (mul_pos hj.sh.basic.pos (vp _)).le (hj.sh.zero.near.trans (by norm_num [tiny]))
  have hb := hj.sh.lower
  rw [hs.2] at hb ha hr hg'
  have ht : M⁻¹*(scale p c i*v (x i))^2 ≤ tol p c x M i := by
    apply le_min (mul_le_of_le_one_right e.wp.le ha)
    exact (mul_le_of_le_one_left (sq_nonneg _) (e.small.trans (by norm_num [cap]))).trans
      (hb.trans (le_add_of_nonneg_left (mul_pos (θp _) e.wp).le))
  exact ⟨(Ew_pos _ _).trans_le (hr.trans ht),min_le_left _ _,hr.trans ht,
    hl.trans ((mul_le_mul_of_nonneg_left hg' e.wp.le).trans ht)⟩

theorem Complete.dust {C : ℝ} (hC : 0 < C) : ∀ᶠ i in l,
    C*max (Core.curve p c Γ i (-K)) (Core.curve p c Γ i K) ≤ tol p c x M i ∧
    C*|vel f (left p c Γ M) i| ≤ tol p c x M i := by
  have hl := ew_small e.L.long.time (by norm_num : (-0.79:ℝ) < 0)
  have hr := ew_small e.R.long.time (by norm_num : (-0.79:ℝ) < 0)
  have h₁ := hl.const_mul (C*K^2*(3*M⁻¹))
  have h₂ := hr.const_mul (C*K^2*(3*M⁻¹))
  have h₃ := hl.const_mul C
  rw [mul_zero] at h₁ h₂ h₃
  filter_upwards [e.tolerance,e.neg,e.pos,e.L.slide,e.R.slide,e.core (-K),e.core K,e.times,
    h₁.eventually_lt_const one_pos,h₂.eventually_lt_const one_pos,h₃.eventually_lt_const one_pos]
    with i hi hn hp ha hb hx hy ht h₁' h₂' h₃'
  constructor
  · rw [mul_max_of_nonneg _ _ hC.le]
    have hh := terminal ha (by simpa only [neg_one_mul] using hx) hn
    have hg := terminal hb (by simpa only [one_mul] using hy) hp
    rw [neg_one_mul,show (-0.8:ℝ) = -0.79+ -0.01 by norm_num,Ew_add] at hh
    rw [one_mul,show (-0.8:ℝ) = -0.79+ -0.01 by norm_num,Ew_add] at hg
    change C*K^2*(3*M⁻¹)*Ew (-0.79) (d i).T < 1 at h₁'
    change C*K^2*(3*M⁻¹)*Ew (-0.79) (t i).T < 1 at h₂'
    unfold Core.curve
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left hh hC.le,hi.2.2.2,
        mul_le_mul_of_nonneg_right h₁'.le (Ew_pos (-0.01) (d i).T).le]
    linarith only [mul_le_mul_of_nonneg_left hg hC.le,hi.2.2.1,
      mul_le_mul_of_nonneg_right h₂'.le (Ew_pos (-0.01) (t i).T).le]
  have hh : |vel f (left p c Γ M) i| ≤ Ew (-0.8) (d i).T := by
    rw [abs_of_neg hn.slope,Ew,← Real.log_le_log_iff (neg_pos.mpr hn.slope) (Real.exp_pos _),
      Real.log_exp]
    have hd := (abs_le.mp ht.1).2
    unfold lg logD at hd
    linarith only [hd,hn.sh.duration]
  rw [show (-0.8:ℝ) = -0.79+ -0.01 by norm_num,Ew_add] at hh
  change C*Ew (-0.79) (d i).T < 1 at h₃'
  linarith only [mul_le_mul_of_nonneg_left hh hC.le,hi.2.2.2,
    mul_le_mul_of_nonneg_right h₃'.le (Ew_pos (-0.01) (d i).T).le]

end

end DH5.Line.Regular
end
