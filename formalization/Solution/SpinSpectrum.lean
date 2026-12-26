module

public import Solution.SweepConfig

/-! ### Control of the squared spectral ratio in the original axes -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def skewEntry (X : QuadField) (m : Point) :=
  (X.fderivCLM m (0,1)).1 - (X.fderivCLM m (1,0)).2

theorem tr_rotate (X : QuadField) (m : Point) (β : ℝ) :
    tr (rotate X β) m = Real.cos β*tr X m + Real.sin β*skewEntry X m := by
  rw [tr_eq,tr_eq,rotate_deriv,rotate_deriv]
  dsimp [turnVec,skewEntry]; ring

theorem jac_rotate (X : QuadField) (m : Point) (β : ℝ) :
    jac (rotate X β) m = jac X m := by
  rw [jac_eq,jac_eq,rotate_deriv,rotate_deriv]
  generalize X.fderivCLM m (1,0) = u
  generalize X.fderivCLM m (0,1) = v
  dsimp [turnVec,det2]
  linear_combination (u.1*v.2-u.2*v.1)*Real.cos_sq_add_sin_sq β

theorem twist_eq (X : QuadField) (m : Point) :
    twist X m = (X.fderivCLM m (1,0)).2 := by
  dsimp [twist,asField,FourCycles.Poly.dx,QuadField.fderivCLM_apply]
  ring

structure TraceBox (X : QuadField) (m : Point) : Prop where
  lo : 3/2 ≤ tr X m
  hi : tr X m ≤ 3
  det : jac X m ≤ 2
  skew : |skewEntry X m| ≤ 1

variable {X : QuadField} {m : Point} {β : ℝ}

theorem skew_base : skewEntry base m₀ = 0 := by norm_num [skewEntry,QuadField.fderivCLM_apply,base,m₀]

theorem trace_box : ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → TraceBox X m := by
  refine (choices_iff (P := localZero) (Q := fun q => TraceBox q.1 q.2)).mp ?_
  let l := choices (𝓝 base) localZero
  have hx : Tendsto Prod.fst l (𝓝 base) := choices_fst
  have hm := (mark_limit hx choices_prop).1
  have hh := hx.prodMk_nhds hm
  have ht := (tr_cont.tendsto (base,m₀)).comp hh
  have hj := (jac_cont.tendsto (base,m₀)).comp hh
  simp only [comp_def,tr_base,jac_base] at ht hj
  have he (v : Point) : Tendsto (fun q : QuadField × Point => q.1.fderivCLM q.2 v) l (𝓝 (base.fderivCLM m₀ v)) :=
    (cont_fderiv_eval.tendsto _).comp (hx.prodMk_nhds (hm.prodMk_nhds tendsto_const_nhds))
  have hs : Tendsto (fun q => skewEntry q.1 q.2) l (𝓝 (skewEntry base m₀)) :=
    ((he (0,1)).fst_nhds).sub (he (1,0)).snd_nhds
  rw [skew_base] at hs
  filter_upwards [ht.eventually_const_lt (by norm_num : (3:ℝ)/2 < 2),
    ht.eventually_lt_const (by norm_num : (2:ℝ)<3),hj.eventually_lt_const one_lt_two,
    hs.abs.eventually_lt_const (show |(0:ℝ)| < 1 by norm_num)] with q ha hb hc hd
  exact ⟨ha.le,hb.le,hc.le,hd.le⟩

theorem TraceBox.diff (h : TraceBox X m) (β : ℝ) :
    |tr (rotate X β) m - tr X m| ≤ 4*|β| := by
  have hc : |Real.cos β-1| ≤ |β| := by simpa using Real.abs_cos_sub_cos_le β 0
  rw [tr_rotate,show Real.cos β*tr X m + Real.sin β*skewEntry X m - tr X m =
      (Real.cos β-1)*tr X m + Real.sin β*skewEntry X m by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul hc (show |tr X m| ≤ 3 by rw [abs_of_pos (by linarith [h.lo])]; exact h.hi)
    (abs_nonneg _) (abs_nonneg _)) (mul_le_mul Real.abs_sin_le_abs h.skew
      (abs_nonneg _) (abs_nonneg _))).trans
  exact le_of_eq (by ring)

theorem TraceBox.squares (h : TraceBox X m) (hb : |β| ≤ 1/8) :
    1 ≤ tr (rotate X β) m ∧ (tr X m)^2-(tr (rotate X β) m)^2 ≤ 28*|β| := by
  obtain ⟨ha,hb'⟩ := abs_le.mp (h.diff β)
  have h₀ : 1 ≤ tr (rotate X β) m := by linarith [h.lo]
  refine ⟨h₀,?_⟩
  rw [sq_sub_sq,mul_comm]
  apply (mul_le_mul (show tr X m - tr (rotate X β) m ≤ 4*|β| by linarith)
    (show tr X m + tr (rotate X β) m ≤ 7 by linarith [h.hi]) (by linarith [h.lo])
    (by positivity)).trans
  exact le_of_eq (by ring)

end DH5
end
