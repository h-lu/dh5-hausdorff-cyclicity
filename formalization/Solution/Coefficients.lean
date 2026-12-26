module

public import Solution.FocusFrame

/-! ### Coefficient convergence in the frozen Euclidean norm -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

theorem tendsto_field {α : Type*} {l : Filter α} {X : α → QuadField} {Y : QuadField}
    (h : ∀ i : Fin 12, Tendsto (fun t => QuadField.toFin (X t) i) l (𝓝 (QuadField.toFin Y i))) :
    Tendsto X l (𝓝 Y) := by
  have hh : Tendsto (fun t => QuadField.toFinCLE (X t)) l (𝓝 (QuadField.toFinCLE Y)) :=
    tendsto_pi_nhds.mpr h
  simpa [Function.comp_def] using
    (QuadField.toFinCLE.symm.continuous.tendsto _).comp hh

theorem analytic_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → QuadField} {a : E}
    (h : ∀ i : Fin 12, AnalyticAt ℝ (fun t => QuadField.toFin (X t) i) a) :
    AnalyticAt ℝ X a := by
  have hh : AnalyticAt ℝ (fun t => QuadField.toFinCLE (X t)) a :=
    AnalyticAt.pi (f := fun i t => QuadField.toFin (X t) i) h
  simpa [Function.comp_def] using (QuadField.toFinCLE.symm.analyticAt _).comp hh

theorem analytic_coef (i : Fin 12) (X : QuadField) :
    AnalyticAt ℝ (fun Y => QuadField.toFin Y i) X :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 12 => ℝ) i).comp
    QuadField.toFinCLE.toContinuousLinearMap).analyticAt X

theorem continuous_coef (i : Fin 12) : Continuous (fun Y => QuadField.toFin Y i) :=
  continuous_iff_continuousAt.mpr fun X => (analytic_coef i X).continuousAt

namespace normalized
variable {p : ℕ → Params}

theorem small (hp : normalized p) :
    Tendsto (fun n => (p n).a₀ * (p n).ε^2) atTop (𝓝 0) ∧
    Tendsto (fun n => (p n).a₁ * (p n).ε) atTop (𝓝 0) ∧
    Tendsto (fun n => (p n).a₂) atTop (𝓝 0) ∧
    Tendsto (fun n => (p n).δ / (p n).ε) atTop (𝓝 0) := by
  obtain ⟨hε,hlim,K,_,hK⟩ := hp
  have hk : Tendsto (fun n => K * (p n).ε) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim.const_mul K
  have est (f : ℕ → ℝ) (h : ∀ᶠ n in atTop, |f n| ≤ K * (p n).ε) :
      Tendsto f atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero f).mpr
      (squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) h hk)
  refine ⟨est _ ?_, est _ ?_, est _ ?_, est _ ?_⟩
  · filter_upwards [hK] with n hn
    rw [abs_mul,abs_pow,abs_of_pos (hε n),pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn.1 (hε n).le
  · filter_upwards [hK] with n hn
    rw [abs_mul,abs_of_pos (hε n)]
    exact mul_le_mul_of_nonneg_right hn.2.1 (hε n).le
  · exact hK.mono fun _ h => h.2.2.1
  · filter_upwards [hK] with n hn
    rw [abs_div,abs_of_pos (hε n),div_le_iff₀ (hε n),mul_assoc,← sq]
    exact hn.2.2.2

theorem before (hp : normalized p) : Tendsto (fun n => beforeStretch (p n)) atTop (𝓝 base) := by
  obtain ⟨ha,hb,hc,hd⟩ := hp.small
  have hε := hp.2.1
  apply tendsto_field
  have ze : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have on : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  intro i
  fin_cases i
  · simpa only [sub_zero] using! hε.sub hd
  · exact ze
  · simpa using! (hd.const_mul 2).sub hε
  · exact ze
  · exact on
  · simpa using! hd.neg
  · exact hc
  · change Tendsto (fun t => (1-(p t).a₁)*(p t).ε) atTop (𝓝 0)
    have h := hε.sub hb
    simpa only [sub_zero,sub_mul,one_mul] using! h
  · simpa using! (tendsto_const_nhds (x := (-1:ℝ))).sub (hc.const_mul 2)
  · exact ha
  · exact hb
  · simpa using! on.add hc

end normalized
end DH5
end
