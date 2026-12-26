module

public import Solution.Exit

/-! ### Variations of the signed slope equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Chart

open Scalar

def Fu (p : Params) (s u : ℝ) := -m₁ p s/M p s - G p s*H p s/(M p s*den p s u^2)
def Fuu (p : Params) (s u : ℝ) := 2*G p s*H p s/den p s u^3

variable {p : Params} {s u : ℝ}

theorem den_d (p : Params) (s u : ℝ) : HasDerivAt (den p s) (M p s) u := by
  simpa only [mul_one] using! ((hasDerivAt_id' u).const_mul (M p s)).add_const (G p s)

theorem F_d (hd : den p s u ≠ 0) : HasDerivAt (F p s) (Fu p s u) u := by
  have hm := M_pos p s
  have h₀ : F p s =ᶠ[𝓝 u] fun z =>
      -m₁ p s/M p s*z - (z*H p s)/(M p s*den p s z) :=
    ((den_d p s u).continuousAt.eventually_ne hd).mono fun _ hz => F_eq p _ _ hz
  apply HasDerivAt.congr_of_eventuallyEq _ h₀
  convert! ((hasDerivAt_id' u).const_mul (-m₁ p s/M p s)).sub
    (((hasDerivAt_id' u).mul_const (H p s)).fun_div ((den_d p s u).const_mul (M p s))
      (mul_ne_zero hm.ne' hd)) using 1
  rw [Fu]; field_simp; unfold den; ring

theorem Fu_d (hd : den p s u ≠ 0) : HasDerivAt (Fu p s) (Fuu p s u) u := by
  have hm := M_pos p s
  convert! (((hasDerivAt_const u (G p s*H p s)).fun_div
    (((den_d p s u).pow 2).const_mul (M p s))
    (mul_ne_zero hm.ne' (pow_ne_zero 2 hd))).const_sub (-m₁ p s/M p s)) using 1
  simp only [Fuu,Pi.pow_apply]
  field_simp; ring

structure Graph (p : Params) (w : ℝ → ℝ) : Prop where
  sign : ∀ s, 0 < den p s (w s)*w s
  ode : ∀ s, HasDerivAt w (F p s (w s)) s

variable {w j : ℝ → ℝ} {C : Orbit} {a b : ℝ}

theorem graph_U (h : marked (normalField p) 0 C) : Graph p (U C) :=
  ⟨fun s => (hit_U h.2 s).sign h,deriv_U h⟩

def left (C : Orbit) := fun s => -V C s

theorem graph_left (h : marked (normalField p) 0 C) : Graph p (left C) :=
  ⟨fun s => (hit_V h.2 s).sign h,fun s => by simpa [Rhs,left] using! (deriv_V h s).neg⟩

namespace Graph
variable (h : Graph p w)
include h

theorem ne (s : ℝ) : den p s (w s) ≠ 0 := left_ne_zero_of_mul (h.sign s).ne'

theorem continuous : Continuous w := continuous_iff_continuousAt.mpr fun s => (h.ode s).continuousAt

theorem cont_Fu : Continuous (fun s => Fu p s (w s)) := by
  have hw := h.continuous
  apply Continuous.sub
  · exact Continuous.div (by unfold m₁; fun_prop) (by unfold M; fun_prop) (fun s => (M_pos _ _).ne')
  apply Continuous.div _ _ (fun s => mul_ne_zero (M_pos _ s).ne' (pow_ne_zero _ (h.ne s))) <;>
    simp only [H,G,M,P,den] <;> fun_prop

theorem cont_Fuu : Continuous (fun s => Fuu p s (w s)) := by
  have hw := h.continuous
  apply Continuous.div _ _ (fun s => pow_ne_zero _ (h.ne s)) <;>
    simp only [H,G,M,P,den] <;> fun_prop

theorem leave (hab : a ≠ b) (hj : C2 j a) (he : w a = j a) (hn : departure (F p) j a ≠ 0) :
    ∃ z, (a < b ∧ Exit (normalField p) point a b w (fun s => Fu p s (w s)) (fun s => Fuu p s (w s))
      (F p) j z) ∨
      (b < a ∧ Exit ((-1:ℝ) • normalField p) point a b w (fun s => Fu p s (w s))
        (fun s => Fuu p s (w s)) (F p) j z) := by
  have hg (t) (_ : t ∈ uIcc b a) : ∀ᶠ z in 𝓝 (w t), HasDerivAt (F p t) (Fu p t z) z :=
    ((den_d p t _).continuousAt.eventually_ne (h.ne t)).mono fun _ hz => F_d hz
  have ht : Trace (domain p) (F p) (min b a) (max b a) w := fun t _ => ⟨h.sign _,h.ode _⟩
  rcases lt_or_gt_of_ne hab with h₁|h₁
  · obtain ⟨z,hz⟩ := ht.exit (frame p) (regular p)
      (fun t _ => mul_pos (sub_pos.mpr h₁) (rate_pos (h.sign t))) hg (fun t _ => Fu_d (h.ne t))
      h.cont_Fu.continuousOn h.cont_Fuu.continuousOn hj he hn
    exact ⟨z,Or.inl ⟨h₁,hz⟩⟩
  have hr : Frame ((-1:ℝ) • normalField p) (F p) (fun s u => -rate p s u) point (domain p) := by
    refine ⟨(frame p).opened,(frame p).rate.neg,?_⟩
    intro y r hu hd
    convert! (frame p).equation hu hd using 1
    rw [QuadField.eval_smul,smul_smul,neg_mul_neg,mul_one]
  obtain ⟨z,hz⟩ := ht.exit hr (regular p)
    (fun t _ => mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (neg_neg_of_pos (rate_pos (h.sign t))))
    hg (fun t _ => Fu_d (h.ne t)) h.cont_Fu.continuousOn h.cont_Fuu.continuousOn hj he hn
  exact ⟨z,Or.inr ⟨h₁,hz⟩⟩

end Graph

end DH5.Chart
end
