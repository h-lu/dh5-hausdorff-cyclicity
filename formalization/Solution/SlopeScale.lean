module

public import Solution.RightCut

/-! ### Dividing out the height at a shrinking regular section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Finite

open Chart
open Upper (pack)

def scaled (p : Params) (a : ℝ) : Params := ⟨p.ε,p.a₀/a,p.a₁/a,p.a₂/a,p.δ/a⟩

theorem scale_G (p : Params) (a s : ℝ) : G (scaled p a) s = G p s / a := by
  unfold G scaled; ring

theorem scale_den (p : Params) (s u : ℝ) {a : ℝ} (ha : a ≠ 0) :
    den p s (a*u) = a * den (scaled p a) s u := by
  rw [den,den,scale_G,show M (scaled p a) s = M p s from rfl]; field_simp

theorem scale_F (p : Params) (s u : ℝ) {a : ℝ} (ha : a ≠ 0) :
    F p s (a*u) = -(u*num p s (a*u)) / den (scaled p a) s u := by
  rw [F,scale_den p s u ha,neg_div,neg_div, mul_assoc,mul_div_mul_left _ _ ha]

variable {ι : Type*} {l : Filter ι} {p : ι → Params} {a s : ι → ℝ} {t : ℝ}

theorem scaled_limit (hp : Tendsto (pack ∘ p) l (𝓝 0))
    (ha : Tendsto (fun i => Bottom.size (p i)/|a i|) l (𝓝 0)) :
    Tendsto (fun i => pack (scaled (p i) (a i))) l (𝓝 0) := by
  have hh (u : Params → ℝ) (hu : ∀ p, |u p| ≤ Bottom.size p) :
      Tendsto (fun i => u (p i)/a i) l (𝓝 0) := by
    apply abs_bound_zero ha
    exact Eventually.of_forall fun i => by
      rw [abs_div]
      exact div_le_div_of_nonneg_right (hu _) (abs_nonneg _)
  have hb (p : Params) : |p.a₀| ≤ Bottom.size p ∧ |p.a₁| ≤ Bottom.size p ∧
      |p.a₂| ≤ Bottom.size p ∧ |p.δ| ≤ Bottom.size p := by
    unfold Bottom.size
    have h₁ := abs_nonneg p.δ
    have h₂ := abs_nonneg p.a₀
    have h₃ := abs_nonneg p.a₁
    have h₄ := abs_nonneg p.a₂
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  exact hp.fst_nhds.prodMk_nhds ((hh Params.a₀ (fun v => (hb v).1)).prodMk_nhds
    ((hh Params.a₁ (fun v => (hb v).2.1)).prodMk_nhds
      ((hh Params.a₂ (fun v => (hb v).2.2.1)).prodMk_nhds
        (hh Params.δ (fun v => (hb v).2.2.2)))))

theorem scale_bound (hu : Tendsto a l (𝓝 0)) (hc : 0 < t) {w : ι → ℝ}
    (hh : ∀ᶠ i in l, 0 < a i ∧ Bottom.size (p i) ≤ a i ^ 4 ∧ t*a i ≤ |w i|) {n : ℕ}
    (hn : n ≤ 3) : Tendsto (fun i => Bottom.size (p i) / |w i ^ n|) l (𝓝 0) := by
  have hv := (hu.div_const (t^n))
  rw [zero_div] at hv
  apply squeeze_zero' _ _ hv
  · exact Eventually.of_forall fun i => div_nonneg (Bottom.size_nonneg _) (abs_nonneg _)
  filter_upwards [hh,hu.eventually_lt_const one_pos] with i hi hj
  obtain ⟨hp,hk,hm⟩ := hi
  rw [abs_pow,div_le_div_iff₀ (pow_pos ((mul_pos hc hp).trans_le hm) _) (by positivity)]
  have hs : a i ^4 ≤ a i ^ (n+1) := pow_le_pow_of_le_one hp.le hj.le (by omega)
  calc
    _ ≤ a i ^ (n+1) * t^n := mul_le_mul_of_nonneg_right (hk.trans hs) (by positivity)
    _ = a i * (t*a i)^n := by rw [pow_succ,mul_pow]; ring
    _ ≤ _ := by gcongr

end DH5.Finite
end
