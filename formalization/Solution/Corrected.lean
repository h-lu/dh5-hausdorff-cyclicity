module

public import Solution.Sections

/-! ### The logarithmic correction in the two charts -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Exterior

open Chart intervalIntegral
open Infinity (Cuts Joined)

def slope (p : Params) := 1+2*p.a₂/3
def L₀ (p : Params) (s : ℝ) := slope p*s+p.a₁/3
def L₁ (p : Params) (x : ℝ) := slope p-p.a₁*x/3
def F (p : Params) (s : ℝ) := L₀ p s/G p s
def R (p : Params) (x : ℝ) := L₁ p x/Bottom.g p x
def J (p : Params) (l r : ℝ) := (∫ x in -r⁻¹..1, R p x) + ∫ s in (-1:ℝ)..l, F p s

theorem correct (p : Params) (s : ℝ) : L₀ p s = P p s + gp p s/3 := by
  unfold L₀ slope P gp; ring

def dg (p : Params) (x : ℝ) := -p.a₂+2*p.a₁*x-3*p.a₀*x^2

theorem vertical (p : Params) (x : ℝ) : L₁ p x = Upper.f p x 0 + dg p x/3 := by
  unfold L₁ slope Upper.f dg; ring

theorem g_deriv (p : Params) (x : ℝ) : HasDerivAt (Bottom.g p) (dg p x) x := by
  have h := hasDerivAt_id' x
  convert! (((h.const_mul p.a₂).const_sub p.δ).add ((h.pow 2).const_mul p.a₁)).sub
    ((h.pow 3).const_mul p.a₀) using 1
  unfold dg; ring

theorem G_deriv (p : Params) (s : ℝ) : HasDerivAt (G p) (gp p s) s := by
  rw [← deriv_G]; exact (show DifferentiableAt ℝ (G p) s by unfold G; fun_prop).hasDerivAt

theorem correct_integral {P Q d L : ℝ → ℝ} {a b : ℝ}
    (hp : Continuous P) (hd : Continuous d) (hQ : ∀ s, HasDerivAt Q (d s) s)
    (hL : ∀ s, L s = P s + d s/3) (hn : ∀ s ∈ uIcc a b, Q s ≠ 0) :
    (∫ s in a..b, L s/Q s) = (∫ s in a..b, P s/Q s) +
      (Real.log (Q b) - Real.log (Q a))/3 := by
  have hc := continuous_iff_continuousAt.mpr fun s => (hQ s).continuousAt
  have hi := (hp.continuousOn.div hc.continuousOn hn).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hj := (hd.continuousOn.div hc.continuousOn hn).intervalIntegrable
    (μ := MeasureTheory.volume)
  change IntervalIntegrable (fun s => P s/Q s) _ _ _ at hi
  change IntervalIntegrable (fun s => d s/Q s) _ _ _ at hj
  rw [← integral_eq_sub_of_hasDerivAt (fun s hs => (hQ s).log (hn s hs)) hj,
    ← integral_div,← integral_add hi (hj.div_const _)]
  exact integral_congr fun s _ => by rw [hL]; ring

variable {p : Params} {C : Orbit} {u : Cuts} (h : Joined p C u)
include h

theorem right : (∫ x in -u.r⁻¹..1, R p x) =
    Upper.T C u.b + (Real.log (Bottom.g p 1)-Real.log (Bottom.g p (-u.r⁻¹)))/3 := by
  have hs : -u.r⁻¹ = u.top.pos := by simp [Cuts.r,Upper.r]
  have hi := h.estimate.location.2.le.trans (by norm_num : (-1:ℝ)/2 ≤ 1)
  rw [hs]
  have hn (x) (hx : x ∈ uIcc u.top.pos 1) : Bottom.g p x ≠ 0 :=
    (h.estimate.g ((uIcc_of_le hi) ▸ hx)).1.ne'
  have he := h.front.transit.integral
  rw [show u.top.x (Upper.T C u.b) = 1 from h.front.arc.terminal] at he
  unfold R
  rw [correct_integral (P := fun x => Upper.f p x 0) (by unfold Upper.f; fun_prop)
    (by unfold dg; fun_prop) (g_deriv p) (vertical p) hn,← he]
  congr 1
  exact integral_congr fun x _ => by rw [Upper.eq_B,one_div,inv_div]

end DH5.Exterior
end
