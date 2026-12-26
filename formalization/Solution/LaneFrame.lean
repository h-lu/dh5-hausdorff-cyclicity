module

public import Solution.LaneSmooth

/-! ### Equivalence of the two side equations with physical motion -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def point (p : Params) (c σ r w : ℝ) :=
  lift p c (σ*Real.exp r,ρ r*w)

variable {p : Params} {c σ : ℝ} (gs : GSimple p c) (hs : σ^2 = 1)

theorem ev (r : ℝ) : v r*Real.exp r = 1 := by rw [v,← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem weight (r : ℝ) : v r*ρ r = m r := by rw [ρ,← mul_assoc,ev,one_mul]

theorem height (p : Params) (c σ r : ℝ) :
    ρ r * H (coeff p c σ) r = -σ * h p c * v r := by
  have hm : m r*(1+v r) = 1 := inv_mul_cancel₀ (add_pos one_pos (vp r)).ne'
  dsimp [H,coeff]
  rw [show ρ r*(-σ*h p c*v r^2*(1+v r)) = -σ*h p c*v r*(v r*ρ r*(1+v r)) by ring,
    weight,hm,mul_one]

include gs

theorem coordinates (r w : ℝ) (σ : ℝ) :
    x p c (point p c σ r w) = σ*Real.exp r ∧ y p c (point p c σ r w) = ρ r*w := by
  have he := project_lift gs.2.2.2.2.ne' (σ*Real.exp r,ρ r*w)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem normal (r w : ℝ) (σ : ℝ) :
    dy p c (point p c σ r w) = σ*Real.exp r*(ρ r*w)+h p c := by
  rw [dy_eq gs.2.2.2.2.ne',gs.1,(coordinates gs r w σ).1,(coordinates gs r w σ).2]
  ring

include hs

theorem horiz (r w : ℝ) :
    v r^2*dx p c (point p c σ r w) = V (coeff p c σ) r w := by
  rw [dx_eq gs.2.2.2.2.ne' gs.1,(coordinates gs r w σ).1,(coordinates gs r w σ).2]
  dsimp only [V,P,Q,R,coeff]
  have hh : v r*Real.exp r = 1 := ev r
  have hρ := weight r
  have hρ' : v r*(v r*ρ r) = 1-m r := by rw [hρ,small_m]
  calc
    _ = A p c*σ^2*(v r*Real.exp r)^2 + σ*d p c*v r*(v r*Real.exp r) + j p c*v r^2 +
        (f p c*(v r*(v r*ρ r))+σ*B p c*(v r*Real.exp r)*(v r*ρ r))*w+
        C p c*(v r*ρ r)^2*w^2 := by ring
    _ = _ := by rw [hh,hs,hρ',hρ]; ring

theorem frame : Plane.Frame (law (coeff p c σ)) ((-σ) • normalField p)
    (point p c σ) (fun r _ => v r) := by
  refine ⟨fun r _ => vp r,by change Continuous (fun z : Point => v z.1); unfold v; fun_prop,?_⟩
  intro r w t he
  have hr : HasDerivAt r (-V (coeff p c σ) (r t) (w t)) t := he.1
  have hw : HasDerivAt w (W (coeff p c σ) (r t) (w t)) t := he.2
  rw [QuadField.eval_smul,smul_smul]
  apply physical (u := fun s => σ*Real.exp (r s)) (v := fun s => ρ (r s)*w s) gs.2.2.2.2.ne'
  · convert! hr.exp.const_mul σ using 1
    rw [← point,← horiz gs hs]
    linear_combination σ*v (r t)*dx p c (point p c σ (r t) (w t)) * ev (r t)
  convert! (((ρ_d _).comp t hr).mul hw) using 1
  dsimp only [comp_apply]
  rw [← point,normal gs,W,mul_add (ρ (r t)),height]
  linear_combination -ρ (r t)*w t*(σ^2*ev (r t) + hs)

end DH5.Line.Lane
end
