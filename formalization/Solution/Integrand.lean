module

public import Solution.ChartSelect

/-! ### A scalar weight cancelling a small angular denominator -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

def Z (p : Params) (α s : ℝ) :=
  gp p s - α*P p s - (3+α)*p.ε^2*s*G p s / M p s

def value (p : Params) (α s u : ℝ) :=
  (Z p α s - (1+α)*u)/den p s u

def score (p : Params) (α w s u : ℝ) :=
  (1+s^2)*(value p α s u + w / M p s)

def gs (p : Params) (c s : ℝ) :=
  p.a₁ + p.a₂*(s+c) + p.δ*(s^2+s*c+c^2)

def zs (p : Params) (α c s : ℝ) :=
  2*p.a₂ + 3*p.δ*(s+c) - α*(1-p.δ*(s+c))

def factor (p : Params) (α c s : ℝ) :=
  zs p α c s / gs p c s - (3+α)*p.ε^2*s / M p s

theorem Z_factored {p : Params} {α c s : ℝ} (h : G p c = 0)
    (he : gp p c = α*P p c) (hg : gs p c s ≠ 0) :
    Z p α s = factor p α c s * G p s := by
  have h₁ : G p s = gs p c s * (s-c) := by
    unfold G gs at *
    linear_combination h
  have h₂ : gp p s - α*P p s = zs p α c s * (s-c) := by
    unfold gp P zs at *
    linear_combination he
  rw [Z,h₂,factor,sub_mul]
  congr 1
  · rw [h₁,← mul_assoc,div_mul_cancel₀ _ hg]
  · ring

theorem value_factored {p : Params} {α c s u : ℝ}
    (h : G p c = 0) (he : gp p c = α*P p c) (hg : gs p c s ≠ 0)
    (hd : den p s u ≠ 0) :
    value p α s u = factor p α c s * (1 - M p s * (u / den p s u)) -
      (1+α)*(u / den p s u) := by
  rw [value,Z_factored h he hg]
  field_simp
  unfold den
  ring

variable {ι κ : Type*} {l : Filter ι} {p : ι → Params} {C : ι → Orbit} {q a : ℝ}
  {c d : ι → ℝ} {x y : ℝ} {α s u : ι → ℝ} {b t r : ℝ}

theorem Family.weight (h : Family l p C q a c d x y) (hq : 0 < q) :
    ∃ (α : ι → ℝ) (b : ℝ), 0 < b ∧ Tendsto α l (𝓝 b) ∧
      (0 < x → ∀ᶠ i in l, gp (p i) (c i) = α i * P (p i) (c i)) := by
  by_cases hx : 0 < x
  · exact ⟨fun i => gp (p i) (c i) / P (p i) (c i),q/x,div_pos hq hx,
      (h.lim_gp h.lim_c).div (h.lim_P h.lim_c) hx.ne',fun _ =>
        ((h.lim_P h.lim_c).eventually_ne hx.ne').mono fun _ hi => (div_mul_cancel₀ _ hi).symm⟩
  exact ⟨fun _ => 1,1,one_pos,tendsto_const_nhds,fun h' => (hx h').elim⟩

theorem Coeff.lim_Z (h : Coeff l p q a) (hα : Tendsto α l (𝓝 b)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => Z (p i) (α i) (s i)) l (𝓝 (q-b*t)) := by
  have hd := ((((hα.const_add 3).mul (h.eps.pow 2)).mul hs).mul (h.lim_G hs)).div
    (h.lim_M hs) one_ne_zero
  simpa [Z] using! ((h.lim_gp hs).sub (hα.mul (h.lim_P hs))).sub hd

theorem Coeff.lim_gs (h : Coeff l p q a) (hc : Tendsto c l (𝓝 x)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => gs (p i) (c i) (s i)) l (𝓝 q) := by
  simpa [gs] using! (h.a₁.add (h.a₂.mul (hs.add hc))).add
    (h.δ.mul (((hs.pow 2).add (hs.mul hc)).add (hc.pow 2)))

theorem Coeff.lim_fac (h : Coeff l p q a) (hq : q ≠ 0) (hα : Tendsto α l (𝓝 b))
    (hc : Tendsto c l (𝓝 x)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => factor (p i) (α i) (c i) (s i)) l (𝓝 (-b/q)) := by
  have hz := ((h.a₂.const_mul 2).add ((h.δ.const_mul 3).mul (hs.add hc))).sub
    (hα.mul (tendsto_const_nhds.sub (h.δ.mul (hs.add hc)) (a := 1)))
  simpa [factor,zs] using! (hz.div (h.lim_gs hc hs) hq).sub
    ((((hα.const_add 3).mul (h.eps.pow 2)).mul hs).div (h.lim_M hs) one_ne_zero)

theorem score_bounded [l.NeBot] {v w : ℝ} (h : Coeff l p q a)
    (hs : Tendsto s l (𝓝 t)) (hv : Tendsto (fun i => value (p i) (α i) (s i) (u i)) l (𝓝 v)) :
    ¬ Tendsto (fun i => score (p i) (α i) w (s i) (u i)) l atTop :=
  not_tendsto_atTop_of_tendsto_nhds (((hs.pow 2).const_add 1).mul
    (hv.add ((tendsto_const_nhds (x := w)).div (h.lim_M hs) one_ne_zero)))

end DH5.Chart
end
