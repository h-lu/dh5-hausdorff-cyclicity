module

public import Solution.Outward

/-! ### The same sloping cuts in the upper and lower coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane

def slant (α H r : ℝ) := (α+(1+α*H)*v r)*(1+v r)
def slope (α H r : ℝ) := -v r*(α+(1+α*H)*(1+2*v r))
def accel (α H r : ℝ) := v r*(α+(1+α*H)*(1+4*v r))

def cut (p : Params) (c σ M r : ℝ) := point p c σ r (slant M⁻¹ (σ*h p c) r)
def level (p : Params) (c : ℝ) (Γ : Orbit) (σ M : ℝ) :=
  Sky.graph p c Γ (-σ*M)
def size (p : Params) (c : ℝ) (Γ : Orbit) (σ M : ℝ) :=
  M*Real.exp (level p c Γ σ M) - σ*h p c
def place (p : Params) (c : ℝ) (Γ : Orbit) (σ M : ℝ) :=
  Real.log (size p c Γ σ M)

theorem slant_d (α H r : ℝ) : HasDerivAt (slant α H) (slope α H r) r := by
  convert! (((v_d r).const_mul (1+α*H)).const_add α).mul ((v_d r).const_add 1) using 1
  unfold slope; ring

theorem slope_d (α H r : ℝ) : HasDerivAt (slope α H) (accel α H r) r := by
  convert! (v_d r).neg.mul
    (((((v_d r).const_mul 2).const_add 1).const_mul (1+α*H)).const_add α) using 1
  simp only [Pi.neg_apply,accel]; ring

theorem slant_smooth (α H : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (slant α H) := by
  unfold slant v; fun_prop
theorem slope_smooth (α H : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (slope α H) := by
  unfold slope v; fun_prop

theorem slant_eq (α H r : ℝ) :
    ρ r*slant α H r = 1+α*(Real.exp r+H) := by
  have := vp r
  rw [ρ,m,slant]
  field_simp
  linear_combination (1+α*H)*ev r

variable {p : Params} {c σ M r : ℝ} {Γ : Orbit}

theorem cut_eq (hs : σ^2 = 1) (hm : 0 < M)
    (hh : 0 < Real.exp r+σ*h p c) :
    cut p c σ M r = Sky.point p c (-σ*M) (Real.log ((Real.exp r+σ*h p c)/M)) := by
  have he : Real.exp (Real.log ((Real.exp r+σ*h p c)/M)) =
      (Real.exp r+σ*h p c)/M := Real.exp_log (div_pos hh hm)
  rw [cut,point,slant_eq,Sky.point,he]
  congr 1
  ext <;> dsimp
  · field_simp
    linear_combination -h p c*hs
  field_simp

theorem size_eq (gs : GSimple p c) (hs : σ^2 = 1) :
    size p c Γ σ M = σ*x p c (edge p c Γ (-σ*M)) := by
  rw [size,level,(edge_eq gs _).1]
  linear_combination -M*Real.exp (Sky.graph p c Γ (-σ*M))*hs

theorem place_eq (hs : σ^2 = 1) (hm : 0 < M) (hz : 0 < size p c Γ σ M) :
    cut p c σ M (place p c Γ σ M) = edge p c Γ (-σ*M) := by
  have he : Real.exp (place p c Γ σ M)+σ*h p c =
      M*Real.exp (level p c Γ σ M) := by rw [place,Real.exp_log hz,size,sub_add_cancel]
  rw [cut_eq hs hm (he.symm ▸ mul_pos hm (Real.exp_pos _)),he,mul_div_cancel_left₀ _ hm.ne',
    Real.log_exp]
  rfl

theorem cut_hit (gs : GSimple p c) (hc : marked (normalField p) 0 Γ)
    (hs : σ^2 = 1) (hm : 0 < M) (hz : 0 < size p c Γ σ M) :
    cut p c σ M (place p c Γ σ M) ∈ Γ := by
  rw [place_eq hs hm hz]
  exact Sky.hit gs hc _

theorem ρ_eq (r : ℝ) : ρ r = Real.exp r^2/(1+Real.exp r) := by
  have := Real.exp_pos r
  rw [ρ,m,v,Real.exp_neg]
  field_simp; ring

theorem m_eq (r : ℝ) : m r = Real.exp r/(1+Real.exp r) := by
  have := Real.exp_pos r
  rw [m,v,Real.exp_neg]
  field_simp; ring

end DH5.Line
end
