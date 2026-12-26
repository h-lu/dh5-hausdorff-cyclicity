module

public import Solution.SharpUpper

/-! ### Eliminating the shear and one translation before the scalar implicit equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Seven

open scoped ContDiff

def pivot (X : QuadField) (b : ℝ) : Point :=
  (-(X.p01+2*X.p02*b)/X.p11,b)
def lin (X : QuadField) (b : ℝ) := X.fderivCLM (pivot X b)
def denom (X : QuadField) (b : ℝ) := (lin X b (0,1)).2-(lin X b (1,0)).1
def shear (X : QuadField) (b : ℝ) := (lin X b (1,0)).2 / denom X b
def height (X : QuadField) (b : ℝ) := (X.eval (pivot X b)).2+shear X b*(X.eval (pivot X b)).1

@[simp] theorem pivot_base (b : ℝ) : pivot base b = (0,b) := by simp [pivot,base]
@[simp] theorem shear_base (b : ℝ) : shear base b = 0 := by
  simp [shear,lin,base,pivot,QuadField.fderivCLM_apply]
@[simp] theorem denom_base : denom base 0 = -1 := by
  norm_num [denom,lin,base,pivot,QuadField.fderivCLM_apply]
@[simp] theorem height_base (b : ℝ) : height base b = -b+b^2 := by
  rw [height,pivot_base,shear_base]
  simp [QuadField.eval,base,pow_two]

theorem aprod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : E → F} {g : E → G} {z : E} (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    AnalyticAt ℝ (fun x => (f x,g x)) z :=
  ((hf.contDiffAt (n := ω)).prodMk hg.contDiffAt).analyticAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {X : E → QuadField} {b : E → ℝ}

theorem pivot_analytic (h : AnalyticAt ℝ X x) (k : AnalyticAt ℝ b x) (he : X x = base) :
    AnalyticAt ℝ (fun i => pivot (X i) (b i)) x := by
  have hh (n : Fin 12) := (analytic_coef n (X x)).comp h
  have ht : AnalyticAt ℝ (fun _ : E => (2:ℝ)) x := analyticAt_const
  have hu : (X x).p11 ≠ 0 := by simp [he,base]
  exact aprod (((hh 2).add ((ht.mul (hh 5)).mul k)).neg.div (hh 4) hu) k

theorem analytic_data (h : AnalyticAt ℝ X x) (k : AnalyticAt ℝ b x)
    (he : X x = base) (hz : b x = 0) :
    AnalyticAt ℝ (fun i => denom (X i) (b i)) x ∧
    AnalyticAt ℝ (fun i => shear (X i) (b i)) x ∧
    AnalyticAt ℝ (fun i => height (X i) (b i)) x := by
  have hp := pivot_analytic h k he
  have ha := Pathway.analytic_linear h hp
  have hd : AnalyticAt ℝ (fun i => denom (X i) (b i)) x :=
    (ha (0,1)).2.sub (ha (1,0)).1
  have hs : AnalyticAt ℝ (fun i => shear (X i) (b i)) x :=
    (ha (1,0)).2.div hd (by rw [he,hz,denom_base]; norm_num)
  have hu : AnalyticAt ℝ (fun i => (X i).eval (pivot (X i) (b i))) x :=
    (QuadField.contDiff_eval ω).contDiffAt.analyticAt.comp (aprod h hp)
  exact ⟨hd,hs,(analyticAt_snd.comp hu).add (hs.mul (analyticAt_fst.comp hu))⟩

theorem exists_shift : ∃ b : QuadField → ℝ, b base = 0 ∧ AnalyticAt ℝ b base ∧
    ∀ᶠ X in 𝓝 base, height X (b X) = 0 := by
  have hc : ContDiffAt ℝ ω (uncurry height) (base,0) :=
    (analytic_data analyticAt_fst analyticAt_snd rfl rfl).2.2.contDiffAt
  have hd : HasDerivAt (height base) (-1) 0 := by
    rw [show height base = fun b => -b+b^2 from funext height_base]
    simpa using! ((hasDerivAt_id' (0:ℝ)).neg.add ((hasDerivAt_id' (0:ℝ)).pow 2))
  obtain ⟨b,hb,ha,hh,_⟩ := implicit_scalar hc (by simp) (by simp [uncurry]) hd (by norm_num)
  exact ⟨b,hb,ha.analyticAt,hh⟩

end DH5.Seven
end
