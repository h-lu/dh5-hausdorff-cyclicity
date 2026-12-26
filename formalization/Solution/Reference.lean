module

public import Solution.ZeroBend

/-! ### An affine reference line and its errors in three charts -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart

def J (p : Params) (c : ℝ) := D p c/M p c
def base (p : Params) (c s : ℝ) := J p c*(c-s)
def low (p : Params) (c t : ℝ) := J p c*(1+c*t)
def high (p : Params) (c w : ℝ) := -(1+w/J p c)/c
def side (p : Params) (c w : ℝ) := c+w/J p c
def Q (p : Params) (c s : ℝ) := p.a₁+p.a₂*(s+c)+p.δ*(s^2+c*s+c^2)
def K (p : Params) (c s u : ℝ) := (-m₁ p s*u+Q p c s)/den p s u
def offset (p : Params) (c : ℝ) (u : ℝ → ℝ) (s : ℝ) := u s-base p c s

theorem factor (p : Params) (c s : ℝ) : G p s = G p c + (s-c)*Q p c s := by
  unfold G Q; ring

variable {p : Params} {c s u : ℝ} {Γ : Orbit}

theorem J_pos (h : LSimple p c) : 0 < J p c := div_pos h.2.2.2.2 (M_pos _ _)

theorem intercept (h : LSimple p c) : J p c * (1+p.ε^2*c) = E p c := by
  have he := h.2.1
  rw [L,sub_eq_zero] at he
  unfold J
  have hm := M_pos p c
  field_simp
  linear_combination -he

theorem product (h : LSimple p c) : J p c * (1-c) = p.a₁+p.a₂*c+p.δ*c^2 := by
  have hh : J p c*M p c = D p c := div_mul_cancel₀ _ (M_pos _ _).ne'
  rw [D_eq] at hh
  have he := intercept h
  unfold M at hh
  unfold E at he
  linear_combination hh - c*he

theorem coeff (h : LSimple p c) (s : ℝ) :
    M p s*J p c-P p s - m₁ p s*base p c s = Q p c s := by
  have he := intercept h
  unfold E at he
  unfold M P Q m₁ base
  linear_combination product h + s*he

theorem ode (h : LSimple p c) (hd : den p s u ≠ 0) :
    F p s u+J p c = K p c s u*(u-base p c s)+J p c*G p c/den p s u := by
  rw [F,K]
  field_simp
  have hv := coeff h s
  unfold num den
  rw [factor p c s]
  unfold base at hv ⊢
  linear_combination u*hv

theorem variation (h : LSimple p c) (hd : den p s u ≠ 0) :
    K p c s u-Fu p s u =
      ((m₁ p s*G p s+M p s*Q p c s)*(u-base p c s)+M p s*J p c*G p c)/den p s u^2 := by
  have hf := ode h hd
  have hm := M_pos p s
  have hu : K p c s u - Fu p s u =
      (m₁ p s*(u-base p c s)+M p s*(F p s u+J p c))/den p s u := by
    have he : Fu p s u = (-2*m₁ p s*u-P p s-F p s u*M p s)/den p s u := by
      rw [Fu,F,H_eq p s u]; field_simp
      unfold num den; ring
    rw [he,K,← sub_div,← coeff h]
    ring
  rw [hu,hf,K]
  field_simp
  unfold den; ring

theorem above (h : LSimple p c) (hc : marked (normalField p) 0 Γ) (s : ℝ) :
    0 < offset p c (U Γ) s := by
  have hh := Line.chart_barrier hc h.2.2.2.2.ne' (Or.inr h.2.1) (hit_U hc.2 s)
  convert! pos_of_mul_pos_right hh (pos_U hc.2 _).le using 1
  rw [offset,base,J]; ring

theorem below (h : LSimple p c) (hc : marked (normalField p) 0 Γ) (s : ℝ) :
    offset p c (left Γ) s < 0 := by
  have hh := Line.chart_barrier hc h.2.2.2.2.ne' (Or.inr h.2.1) (hit_V hc.2 s)
  convert! neg_of_mul_pos_right hh (neg_nonpos.mpr (pos_V hc.2 _).le) using 1
  rw [offset,base,J,left]; ring

end DH5.Guide
end
