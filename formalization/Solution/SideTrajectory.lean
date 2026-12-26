module

public import Solution.SideClock

/-! ### The scaled equations for first encounters with the core -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def logX (p : Params) (c σ : ℝ) (z : Point) := Real.log (σ*x p c z)
def scaled (p : Params) (c σ : ℝ) (z : Point) := y p c z/ρ (logX p c σ z)

variable {p : Params} {c σ t : ℝ} {γ : ℝ → Point}
    (gs : GSimple p c) (hs : σ^2 = 1)

include hs in
theorem signed_eq (p : Params) (c : ℝ) {z : Point} (hz : 0 < σ*x p c z) :
    σ*Real.exp (logX p c σ z) = x p c z := by
  rw [logX,Real.exp_log hz,← mul_assoc,← sq,hs,one_mul]

include gs hs

theorem recover {z : Point} (hz : 0 < σ*x p c z) :
    point p c σ (logX p c σ z) (scaled p c σ z) = z := by
  rw [point,signed_eq hs p c hz,scaled,mul_div_cancel₀ _ (ρp _).ne']
  exact lift_project gs.2.2.2.2.ne' z

theorem solve (hx : 0 < σ*x p c (γ t)) (hd : HasDerivAt γ
    (((σ*x p c (γ t))⁻¹ * -σ) • (normalField p).eval (γ t)) t) :
    Plane.Solves (law (coeff p c σ)) (logX p c σ ∘ γ) (scaled p c σ ∘ γ) t := by
  let r := logX p c σ ∘ γ
  let w := scaled p c σ ∘ γ
  let q := coeff p c σ
  have hv : v (r t) = (σ*x p c (γ t))⁻¹ := by rw [v,Real.exp_neg]; simp [r,logX,Real.exp_log hx]
  have he : point p c σ (r t) (w t) = γ t := recover gs hs hx
  let a := v (r t) * -σ
  have hd' : HasDerivAt γ (a • (normalField p).eval (γ t)) t := by unfold a; rwa [hv]
  have hu : HasDerivAt (fun s => (γ s).1) (a*((normalField p).eval (γ t)).1) t := hd'.fst
  have hw : HasDerivAt (fun s => (γ s).2) (a*((normalField p).eval (γ t)).2) t := hd'.snd
  have hz := hw.sub (hu.const_mul c)
  have hd₁ : HasDerivAt (x p c ∘ γ) (a*dx p c (γ t)) t := by
    convert! (((hu.const_mul (D p c)).add (hz.const_mul (E p c))).sub_const (h p c)) using 1
    dsimp [dx,linear,Z]; ring
  have hd₂ : HasDerivAt (y p c ∘ γ) (a*dy p c (γ t)) t := by
    convert! (((hz.const_mul (D p c)).div_const (M p c)).const_add 1) using 1
    dsimp [dy,linear,Z]; ring
  have hr : HasDerivAt r (-V q (r t) (w t)) t := by
    convert! (hd₁.const_mul σ).log hx.ne' using 1
    change -V (coeff p c σ) (r t) (w t) = σ*(a*dx p c (γ t))/(σ*x p c (γ t))
    rw [← horiz gs hs,he,div_eq_mul_inv,← hv]
    unfold a
    linear_combination v (r t)^2*dx p c (γ t)*hs
  refine ⟨hr,?_⟩
  have hy : y p c (γ t) = ρ (r t)*w t := by unfold w scaled; exact (mul_div_cancel₀ _ (ρp _).ne').symm
  have hh : a*dy p c (γ t) = -ρ (r t)*w t + ρ (r t)*H q (r t) := by
    have hb := normal gs (r t) (w t) σ
    rw [he] at hb
    unfold a q
    rw [hb,height]
    linear_combination -ρ (r t)*w t*(σ^2*ev (r t)+hs)
  convert! hd₂.div ((ρ_d _).comp t hr) (ρp _).ne' using 1
  change W q (r t) (w t) =
    (a*dy p c (γ t)*ρ (r t)-y p c (γ t)*(l (r t)*ρ (r t)* -V q (r t) (w t)))/ρ (r t)^2
  rw [hh,hy,W]
  have hp := ρp (r t)
  field_simp; ring

structure Arc (p : Params) (c σ T : ℝ) (Γ : Orbit) (r w : ℝ → ℝ) : Prop where
  duration : 0 < T
  orbit : ∀ t ∈ Icc 0 T, point p c σ (r t) (w t) ∈ Γ
  positive : ∀ t ∈ Icc 0 T, 0 < w t
  earlier : ∀ t ∈ Ico 0 T, r T < r t
  equation : ∃ a b, a < 0 ∧ T < b ∧
    ∀ t ∈ Icc a b, Plane.Solves (law (coeff p c σ)) r w t

theorem arc {Γ : Orbit} (hc : marked (normalField p) 0 Γ)
    {z : Point} (hz : z ∈ Γ) {b : ℝ} (hb : |h p c| < b) (hi : b < σ*x p c z) :
    ∃ T r w, Arc p c σ T Γ r w ∧ point p c σ (r 0) (w 0) = z ∧ Real.exp (r T) = b := by
  obtain ⟨γ,T,hT,h₀,h₁,h₂,h₃,h₄⟩ := stop gs hc hs hz hb hi
  have hh (t : ℝ) (ht : t ∈ Icc 0 T) := (h₄ t ht).self_of_nhds.1
  have hu := (abs_nonneg _).trans_lt hb
  refine ⟨T,logX p c σ ∘ γ,scaled p c σ ∘ γ,⟨hT,?_,?_,?_,?_⟩,?_,?_⟩
  · intro t ht; rw [comp_apply,comp_apply,recover gs hs (hh _ ht)]; exact h₃ _
  · intro t _
    exact div_pos (barrier hc gs.2.2.2.2.ne' (Or.inl gs.1) (h₃ _)) (ρp _)
  · intro t ht
    rw [comp_apply,comp_apply,logX,h₁,logX]
    exact Real.log_lt_log hu (h₂ _ ht)
  · exact wider hT.le (fun t ht => (h₄ t ht).mono fun _ h => solve gs hs h.1 h.2)
  · rw [comp_apply,comp_apply,recover gs hs (hh 0 (left_mem_Icc.mpr hT.le)),h₀]
  rw [comp_apply,logX,h₁,Real.exp_log hu]

end DH5.Line.Lane
end
