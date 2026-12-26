module

public import Solution.LeftArc

/-! ### Uniform base coordinates for the logarithmic left chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Left

open Chart Infinity Track
open Upper (pack unpack Pack height)

def scale (p : Params) (s : ℝ) : Params := ⟨p.ε,p.a₀/s^2,p.a₁/s,p.a₂,p.δ⟩

def scaledG (p : Params) (s r : ℝ) :=
  p.a₀/(Real.exp r)^2 + p.a₁/Real.exp r + p.a₂ + p.δ*(s*Real.exp r)

def model (p : Params) (s w r : ℝ) :=
  (scaledG p s r - M p (s*Real.exp r)*(w/(Real.exp r)^2)) /
    (1-p.δ*(s*Real.exp r)-m₁ p (s*Real.exp r)*(s*Real.exp r)*(w/(Real.exp r)^2))

def law : Law (Pack × ℝ) := fun z r => model (unpack z.1.1) z.1.2 z.2 r

theorem model_eq (p : Params) (s w r : ℝ) (hs : 0 < s) :
    model (scale p s) s (w/s^2) r =
      -LogSlope.gap p (s*Real.exp r) w/(s*Real.exp r*LogSlope.rise p (s*Real.exp r) w) := by
  have he := Real.exp_pos r
  have hh : scaledG (scale p s) s r = G p (s*Real.exp r)/(s*Real.exp r)^2 := by
    dsimp [scaledG,scale,G]; field_simp
  rw [model,hh]
  have h₁ : M (scale p s) (s*Real.exp r) = M p (s*Real.exp r) := rfl
  have h₂ : m₁ (scale p s) (s*Real.exp r) = m₁ p (s*Real.exp r) := rfl
  rw [h₁,h₂,show (scale p s).δ = p.δ from rfl]
  rw [show 1-p.δ*(s*Real.exp r)-m₁ p (s*Real.exp r)*(s*Real.exp r)*(w/s^2/(Real.exp r)^2) =
      LogSlope.rise p (s*Real.exp r) w / (s*Real.exp r) by
        rw [LogSlope.rise,P]; field_simp]
  rw [LogSlope.gap]
  field_simp; ring

def parameters (p : Params) (x : ℝ) := (pack (scale p (Real.exp x)),Real.exp x)

theorem describe (p : Params) (a t x r : ℝ) :
    A p a t (x+r) = law (parameters p x,offset a t x) r := by
  rw [A,Real.exp_add]
  exact (model_eq p _ _ _ (Real.exp_pos x)).symm

theorem patch (p : Params) (a t x : ℝ) :
    Patch law (parameters p x) (offset a t x) (A p a) (B p) t x := by
  refine ⟨?_,describe p a t x,?_⟩
  · intro r
    simpa [A,height,offset,B,LogSlope.gap,LogSlope.rise] using! describe p 0 t x r
  intro s
  have he : offset a s x = offset a t x*Real.exp (t-s) := by
    rw [offset,offset,height,height,div_mul_eq_mul_div,mul_assoc,← Real.exp_add,
      show -t+(t-s) = -s by ring]
  simpa only [add_zero,he] using! describe p a s x 0

theorem smooth (s : ℝ) :
    ContDiffAt ℝ 4 (uncurry law) (((0,s),0),0) ∧ ∀ r, law ((0,s),0) r = 0 := by
  constructor
  · unfold law model
    apply ContDiffAt.div
    · simp only [scaledG,unpack,M]
      fun_prop (disch := positivity)
    · simp only [unpack,m₁]
      fun_prop (disch := positivity)
    simp [unpack]
  intro r; simp [law,model,scaledG,unpack]

end DH5.Left
end
