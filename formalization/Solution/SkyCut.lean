module

public import Solution.OutReturn

/-! ### Logarithmic reparametrization of the two upper sections -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

def linLog (A B t : ℝ) := Real.log (A*Real.exp t+B)
def up (p : Params) (c M : ℝ) := linLog M (h p c) ∘ Sky.out p c M ∘
  linLog M⁻¹ (M⁻¹*h p c)

theorem linLog_d {A B t : ℝ} (hh : 0 < A*Real.exp t+B) :
    HasDerivAt (linLog A B) (A*Real.exp t/(A*Real.exp t+B)) t :=
  (((Real.hasDerivAt_exp t).const_mul A).add_const B).log hh.ne'

theorem linLog_jet {A B t : ℝ} (ha : 0 < A) (hh : 0 < A*Real.exp t+B) :
    C2 (linLog A B) t ∧ 0 < deriv (linLog A B) t ∧
      deriv (linLog A B) t-1 = -B/(A*Real.exp t+B) ∧
      bend (linLog A B) t = B/(A*Real.exp t+B) := by
  have hu : C2 (linLog A B) t := by
    apply ContDiffAt.log (f := fun r => A*Real.exp r+B) _ hh.ne'
    fun_prop
  have hv : deriv (linLog A B) =ᶠ[𝓝 t] fun s => A*Real.exp s/(A*Real.exp s+B) := by
    filter_upwards [(((Real.hasDerivAt_exp t).const_mul A).add_const B).continuousAt.tendsto.eventually_const_lt hh]
      with s hs
    exact (linLog_d hs).deriv
  rw [bend,dd,hv.deriv_eq,hv.eq_of_nhds]
  have hd := (Real.hasDerivAt_exp t).const_mul A
  rw [(hd.fun_div (hd.add_const B) hh.ne').deriv]
  refine ⟨hu,div_pos (by positivity) hh,?_,?_⟩ <;> field_simp <;> ring

variable {p : Params} {c M : ℝ} {Γ : Orbit}

theorem frontlin (hm : 0 < M) {t : ℝ} (hh : 0 < Real.exp t+h p c) :
    cut p c 1 M t = Sky.point p c (-M) (linLog M⁻¹ (M⁻¹*h p c) t) := by
  rw [cut_eq (by norm_num : (1:ℝ)^2=1) hm (by rwa [one_mul]),neg_one_mul,one_mul,
    linLog,← mul_add,inv_mul_eq_div]

theorem backlin (hm : 0 < M) {t : ℝ} (hh : 0 < M*Real.exp t+h p c) :
    cut p c (-1) M (linLog M (h p c) t) = Sky.point p c M t := by
  rw [cut,Lane.point,linLog,slant_eq,Real.exp_log hh,Sky.point]
  congr 1
  ext <;> dsimp <;> field_simp <;> ring

theorem sizes (p : Params) (c : ℝ) (Γ : Orbit) (M : ℝ) :
    size p c Γ 1 M = M*Real.exp (Sky.graph p c Γ (-M))-h p c ∧
    size p c Γ (-1) M = M*Real.exp (Sky.graph p c Γ M)+h p c := by
  simp [size,level]

theorem front (hm : 0 < M) (hh : 0 < size p c Γ 1 M) :
    linLog M⁻¹ (M⁻¹*h p c) (place p c Γ 1 M) = Sky.graph p c Γ (-M) := by
  rw [linLog,place,Real.exp_log hh,← mul_add,(sizes _ _ _ _).1,sub_add_cancel,
    inv_mul_cancel_left₀ hm.ne',Real.log_exp]

theorem back_eq (p : Params) (c : ℝ) (Γ : Orbit) (M : ℝ) :
    linLog M (h p c) (Sky.graph p c Γ M) = place p c Γ (-1) M := by
  rw [linLog,place,(sizes _ _ _ _).2]

end DH5.Line
end
