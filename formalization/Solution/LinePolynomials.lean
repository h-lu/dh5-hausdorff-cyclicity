module

public import Solution.Endpoint
public import Solution.Cubic

/-! ### The two tests for a finite invariant line -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
open Chart

theorem D_eq (p : Params) (s : ℝ) :
    D p s = p.a₁ + (1+2*p.a₂)*s + 2*p.δ*s^2 := by
  rw [D,deriv_G]
  unfold P gp; ring

theorem neg_L_eq (p : Params) (s : ℝ) :
    -L p s = cubic (p.a₁-1-p.a₂) (1+2*p.a₂-p.δ+p.ε^2*p.a₁)
      (p.ε^2*p.a₂+2*p.δ) (p.ε^2*p.δ) s := by
  rw [L,D_eq]
  unfold E M cubic; ring

theorem H_cubic (p : Params) (s : ℝ) :
    H p s = cubic (-p.a₀) (1-p.a₁+p.ε^2*p.a₀) (p.ε^2*p.a₁-p.δ-p.a₂)
      (p.ε^2-p.δ+p.ε^2*p.a₂) s := by
  unfold H M P G cubic; ring

theorem G_second (p : Params) (s : ℝ) :
    iteratedDeriv 2 (G p) s / 2 = p.a₂+3*p.δ*s := by
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,funext (deriv_G p)]
  have h := hasDerivAt_id' s
  have hd := ((h.const_mul (2*p.a₂)).const_add p.a₁).add
    ((h.pow 2).const_mul (3*p.δ))
  have he : deriv (gp p) s = _ := hd.deriv
  rw [he]
  ring

theorem expansion_G (p : Params) (r v : ℝ) :
    G p (r+v) = G p r + v*(gp p r+(p.a₂+3*p.δ*r)*v+p.δ*v^2) := by
  unfold gp G
  ring

theorem disc_G {p : Params} {r : ℝ} (hδ : 0 < p.δ) (hr : G p r = 0)
    (hg : 0 < gp p r) (hu : ∀ t, G p t = 0 → t = r) :
    0 < 4 * deriv (G p) r * p.δ - (iteratedDeriv 2 (G p) r / 2)^2 := by
  rw [deriv_G,G_second]
  let v := -(p.a₂+3*p.δ*r)/(2*p.δ)
  let Q := fun x : ℝ => gp p r+(p.a₂+3*p.δ*r)*x+p.δ*x^2
  have hq : 0 < Q 0 := by simpa [Q] using hg
  have hv : 0 < Q v := by
    by_contra! hl
    have hc : Continuous Q := by unfold Q; fun_prop
    obtain ⟨x,hx⟩ := intermediate_value_univ v 0 hc ⟨hl,hq.le⟩
    have hy := hu (r+x) (by rw [expansion_G,hr,show gp p r+(p.a₂+3*p.δ*r)*x+p.δ*x^2 = 0 from hx]; ring)
    have hx0 : x = 0 := by linarith only [hy]
    exact hq.ne' (hx0 ▸ hx)
  convert mul_pos (show 0 < 4*p.δ by positivity) hv using 1
  unfold Q v
  field_simp
  ring

theorem rootLocation.slope_G {p : Params} (h : rootLocation p 1) {t : ℝ} (he : G p t = 0) :
    |t| ≤ 3 := by
  have h₁ : homG p 1 t = 0 := (Pre.poly_one_G p t).trans he
  have h₂ := ((h 1 t (Or.inl one_ne_zero)).1 h₁).2.2
  rw [div_one] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₂.1,h₂.2]

theorem rootLocation.slope_H {p : Params} (h : rootLocation p 1) {t : ℝ} (he : H p t = 0) :
    |t| ≤ 3 := by
  have h₁ : homH p 1 t = 0 := (Pre.poly_one_H p t).trans he
  have h₂ := ((h 1 t (Or.inl one_ne_zero)).2 h₁).2.2
  rw [div_one] at h₂
  rw [abs_le]
  constructor <;> linarith only [h₂.1,h₂.2]

end DH5
end
