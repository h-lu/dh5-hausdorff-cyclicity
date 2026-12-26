module

public import Solution.ExampleSupply

/-! ### Physical coordinates and the orientation over the entire closed band -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

variable {a b τ c ε β k : ℝ}

theorem flat (hk : 0 < k) (n : ℕ) :
    Tendsto (fun e : ℝ => Real.exp (-k/e)/e^n) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun e : ℝ => k/e) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hk
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply abs_bound_zero ht
  filter_upwards [hh.eventually (Line.Core.power_exp (1/k^(n+1)) (n+1)),
    eventually_mem_nhdsWithin] with e hi he
  change 0 < e at he
  have hu : 1/e^(n+1) ≤ Real.exp (k/e) := by
    rw [div_pow,show 1/k^(n+1)*(k^(n+1)/e^(n+1)) = 1/e^(n+1) by field_simp] at hi
    exact hi
  rw [neg_div,Real.exp_neg,abs_of_pos (by positivity : 0 < (Real.exp (k/e))⁻¹/e^n),div_le_iff₀ (by positivity),
    inv_le_iff_one_le_mul₀ (Real.exp_pos _),← pow_succ']
  rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hu

@[simp] theorem at_zero (a b τ c : ℝ) : exampleField a b τ c 0 = base := by
  simp [exampleField,base]

theorem analytic (a b τ c : ℝ) : AnalyticAt ℝ (exampleField a b τ c) 0 := by
  apply analytic_field
  intro i
  fin_cases i <;> simp [QuadField.toFin,exampleField] <;> fun_prop

theorem limit {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 c)) (a b τ : ℝ) :
    Tendsto (fun e => exampleField a b τ (g e) e) (𝓝[>] 0) (𝓝 base) := by
  have hu : Continuous (fun z : ℝ × ℝ => exampleField a b τ z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_field
    intro i
    fin_cases i <;> simp [QuadField.toFin,exampleField] <;> exact Continuous.tendsto (by fun_prop) _
  simpa only [at_zero,comp_def] using (hu.tendsto (c,0)).comp
    (hg.prodMk_nhds (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))

theorem zero (a b τ c ε : ℝ) : localZero (exampleField a b τ c ε) m₀ := by
  refine ⟨?_,by norm_num [m₀]⟩
  ext <;> dsimp [QuadField.eval,exampleField,m₀] <;> ring

theorem east (a b τ c ε : ℝ) :
    (exampleField a b τ c ε).fderivCLM m₀ (1,0) = (1,ε) := by
  ext <;> simp [exampleField,m₀,QuadField.fderivCLM_apply]; ring

theorem focus (a b τ c : ℝ) (hε : 0 < ε) : spectrum (exampleField a b τ c ε) m₀ 1 ε := by
  refine ⟨(zero _ _ _ _ _).1,one_ne_zero,hε,?_,?_⟩
  · rw [tr_eq,east]; simp [exampleField,QuadField.fderivCLM_apply,m₀]; ring
  rw [jac_eq,east]; simp [exampleField,QuadField.fderivCLM_apply,m₀,det2]; ring

theorem order (hk : 0 < k) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a b τ c β : ℝ,
    |β| ≤ Real.exp (-k/ε) → commonSense (rotate (exampleField a b τ c ε) β) m₀ 1 := by
  have ht : ∀ᶠ x in 𝓝 (0:ℝ), 1/2 < Real.cos x :=
    Real.continuous_cos.continuousAt.eventually_const_lt (by norm_num)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp ht
  have hu := flat hk 0
  simp only [pow_zero,div_one] at hu
  filter_upwards [hu.eventually_lt_const hr,(flat hk 1).eventually_lt_const
    (by norm_num : (0:ℝ)<1/2),eventually_mem_nhdsWithin] with ε hi hj he a b τ c β hβ
  change 0 < ε at he
  have hc := hh (y := β) (by simpa [Real.dist_eq] using hβ.trans_lt hi)
  rw [pow_one,div_lt_iff₀ he] at hj
  refine ⟨.inl rfl,fun _ hm => orient_of_twist hm ((zero _ _ _ _ _).rotate β).1 ?_⟩
  rw [one_mul,twist_eq,rotate_deriv,east]
  dsimp [turnVec]
  linarith only [(abs_le.mp (Real.abs_sin_le_abs : |Real.sin β| ≤ |β|)).1,hβ,hj,mul_lt_mul_of_pos_right hc he]

end DH5.Three
end
