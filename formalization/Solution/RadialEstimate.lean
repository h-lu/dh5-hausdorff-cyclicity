module

public import Solution.Ray
public import Solution.Coefficients

/-! ### An estimate with three fixed reference rays

Write r(v) for the reciprocal radius. The functional at a contact point
is dominated by r everywhere. Its two coefficients are thus controlled
by the sum of r at (1,1), (-1,1), (0,-1). The equation at the contact
point gives a quantitative version of the limiting polar equation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

theorem cont_fderiv_eval : Continuous (fun x : QuadField × Point × Point =>
    x.1.fderivCLM x.2.1 x.2.2) := by
  have h (i : Fin 12) := (continuous_coef i).comp
    (continuous_fst : Continuous (Prod.fst : QuadField × Point × Point → QuadField))
  have h₁ : Continuous (fun x : QuadField × Point × Point => x.1.p10) := h 1
  have h₂ : Continuous (fun x : QuadField × Point × Point => x.1.p01) := h 2
  have h₃ : Continuous (fun x : QuadField × Point × Point => x.1.p20) := h 3
  have h₄ : Continuous (fun x : QuadField × Point × Point => x.1.p11) := h 4
  have h₅ : Continuous (fun x : QuadField × Point × Point => x.1.p02) := h 5
  have h₇ : Continuous (fun x : QuadField × Point × Point => x.1.q10) := h 7
  have h₈ : Continuous (fun x : QuadField × Point × Point => x.1.q01) := h 8
  have h₉ : Continuous (fun x : QuadField × Point × Point => x.1.q20) := h 9
  have h₁₀ : Continuous (fun x : QuadField × Point × Point => x.1.q11) := h 10
  have h₁₁ : Continuous (fun x : QuadField × Point × Point => x.1.q02) := h 11
  simp only [QuadField.fderivCLM_apply]
  fun_prop

theorem cont_quad : Continuous (fun x : QuadField × Point => quad x.1 x.2) := by
  have h (i : Fin 12) := (continuous_coef i).comp
    (continuous_fst : Continuous (Prod.fst : QuadField × Point → QuadField))
  have h₃ : Continuous (fun x : QuadField × Point => x.1.p20) := h 3
  have h₄ : Continuous (fun x : QuadField × Point => x.1.p11) := h 4
  have h₅ : Continuous (fun x : QuadField × Point => x.1.p02) := h 5
  have h₉ : Continuous (fun x : QuadField × Point => x.1.q20) := h 9
  have h₁₀ : Continuous (fun x : QuadField × Point => x.1.q11) := h 10
  have h₁₁ : Continuous (fun x : QuadField × Point => x.1.q02) := h 11
  unfold quad
  fun_prop

@[simp] theorem base_linear (v : Point) : base.fderivCLM m₀ v = v := by
  ext <;> norm_num [base,m₀,QuadField.fderivCLM_apply]

@[simp] theorem base_quad (v : Point) : quad base v = v.2 • v := by
  ext <;> simp [quad,base] <;> ring

namespace Gauge
variable {X : QuadField} {m v : Point} {C : Orbit}

def total (C : Orbit) (m : Point) : ℝ := rad C m (1,1) + rad C m (-1,1) + rad C m (0,-1)

def weight (p : Point) : ℝ := |p.1| + |p.2|

def err (X : QuadField) (m v : Point) : ℝ :=
  weight (X.fderivCLM m v - v) + weight (quad X v - v.2 • v)

theorem err_nonneg (X : QuadField) (m v : Point) : 0 ≤ err X m v := by
  unfold err weight; positivity

theorem err_tendsto {α : Type*} {l : Filter α} {Y : α → QuadField} {z : α → Point}
    (hy : Tendsto Y l (𝓝 base)) (hz : Tendsto z l (𝓝 m₀)) (v : Point) :
    Tendsto (fun t => err (Y t) (z t) v) l (𝓝 0) := by
  have h₁ := (cont_fderiv_eval.tendsto (base,m₀,v)).comp
    (hy.prodMk_nhds (hz.prodMk_nhds tendsto_const_nhds))
  have h₂ := (cont_quad.tendsto (base,v)).comp (hy.prodMk_nhds tendsto_const_nhds)
  have hw : Continuous weight := by unfold weight; fun_prop
  have h₁' := (hw.tendsto _).comp (h₁.sub (tendsto_const_nhds (x := v)))
  have h₂' := (hw.tendsto _).comp (h₂.sub (tendsto_const_nhds (x := v.2 • v)))
  simpa [Function.comp_def, err, weight] using h₁'.add h₂'

theorem total_nonneg (hm : inside C m) : 0 ≤ total C m :=
  add_nonneg (add_nonneg (rad_nonneg hm _) (rad_nonneg hm _)) (rad_nonneg hm _)

theorem coeff_le (hm : inside C m) {n : Point} (h : ∀ w, form n w ≤ rad C m w) :
    |n.1| ≤ total C m ∧ |n.2| ≤ total C m := by
  have h₁ := h (1,1)
  have h₂ := h (-1,1)
  have h₃ := h (0,-1)
  simp [form] at h₁ h₂ h₃
  have ha := rad_nonneg hm (1,1)
  have hb := rad_nonneg hm (-1,1)
  have hc := rad_nonneg hm (0,-1)
  simp only [total,abs_le]
  constructor <;> constructor <;> linarith only [h₁,h₂,h₃,ha,hb,hc]

theorem error_le (h : marked X m C) (he : X.eval m = 0) (hv : v ≠ 0) :
    |rad C m v * (rad C m v + v.2)| ≤ total C m * err X m v * (rad C m v + 1) := by
  obtain ⟨n,hn,hm,hode⟩ := rad_support h hv he
  obtain ⟨h₁,h₂⟩ := coeff_le h.2 hm
  have hr := rad_nonneg h.2 v
  have ht := total_nonneg h.2
  have hf (w : Point) : |form n w| ≤ total C m * weight w := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,weight,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
  let a := X.fderivCLM m v - v
  let b := quad X v - v.2 • v
  have heq : rad C m v * (rad C m v + v.2) = -(rad C m v * form n a + form n b) := by
    unfold a b
    rw [form_sub,form_sub,form_smul,hn]
    linarith only [hode]
  rw [heq,abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hr]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hf a) hr) (hf b)).trans
  change _ ≤ total C m * (weight a + weight b) * _
  have hw (w : Point) : 0 ≤ weight w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith only [mul_nonneg ht (hw a),mul_nonneg (mul_nonneg ht (hw b)) hr]

theorem upper (h : marked X m C) (he : X.eval m = 0) (x : ℝ) :
    rad C m (x,1) ≤ total C m * err X m (x,1) := by
  have hr := rad_nonneg h.2 (x,1)
  apply le_of_mul_le_mul_right _ (show 0 < rad C m (x,1) + 1 by linarith)
  exact (le_abs_self _).trans (error_le h he (v := (x,1)) (by simp))

theorem south (h : marked X m C) (he : X.eval m = 0)
    (ha : err X m (1,1) < 1/4) (hb : err X m (-1,1) < 1/4)
    (hc : err X m (0,-1) < 1/6) :
    total C m ≤ 4 ∧ |rad C m (0,-1) - 1| ≤ 6 * err X m (0,-1) := by
  let r := rad C m (0,-1)
  have hr : 0 < r := (rad_hit h.2 (v := (0,-1)) (by norm_num)).1
  have ht := total_nonneg h.2
  have h₁ := (upper h he 1).trans (mul_le_mul_of_nonneg_left ha.le ht)
  have h₂ := (upper h he (-1)).trans (mul_le_mul_of_nonneg_left hb.le ht)
  have h₃ : total C m ≤ 2*r := by unfold r; unfold total at *; linarith only [h₁,h₂]
  have h₄ := error_le h he (v := (0,-1)) (by norm_num)
  change |r * (r + -1)| ≤ total C m * err X m (0,-1) * (r+1) at h₄
  have h₅ := err_nonneg X m (0,-1)
  rw [abs_mul,abs_of_pos hr,← sub_eq_add_neg] at h₄
  have h₆ : |r-1| ≤ 2 * err X m (0,-1) * (r+1) := by
    apply le_of_mul_le_mul_left _ hr
    apply h₄.trans
    rw [← mul_assoc,← mul_assoc]
    gcongr
    rwa [mul_comm r]
  have h₇ : r ≤ 2 := by
    have h₈ := mul_le_mul_of_nonneg_right hc.le (show 0 ≤ r+1 by linarith)
    linarith only [h₈,h₆,le_abs_self (r-1)]
  refine ⟨by linarith only [h₇,h₃],h₆.trans ?_⟩
  nlinarith only [h₇,h₅]

end Gauge
end DH5
end
