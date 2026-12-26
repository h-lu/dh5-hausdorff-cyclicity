module

public import Solution.WindowLogs

/-! ### Recovering the actual scale of the line from its differential coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {p : ℕ → Params} {r : ℕ → ℝ} {C : ℕ → Orbit}

theorem model_D (p : ℕ → Params) (r : ℕ → ℝ) :
    (model p).D (seq r) = seq fun i => D (p i) (r i) := by simp_rw [D_eq]; rfl

theorem model_L (p : ℕ → Params) (r : ℕ → ℝ) :
    (model p).L (seq r) = seq fun i => L (p i) (r i) := by
  simp_rw [L,D_eq]; rfl

theorem model_h (p : ℕ → Params) (r : ℕ → ℝ) :
    (model p).h (seq r) = seq fun i => h (p i) (r i) := by
  rw [Model.h,model_L,model_D]; rfl

theorem model_slope (p : ℕ → Params) (r : ℕ → ℝ) :
    (model p).slope (seq r) = seq fun i => Line.d (p i) (r i) := by
  simp_rw [Line.d,Line.B,Line.S,Line.A,h,L,D_eq]
  rfl

theorem model_intercept (p : ℕ → Params) (r : ℕ → ℝ) :
    (model p).intercept (seq r) = seq fun i => Line.j (p i) (r i) := by
  simp_rw [Line.j,Line.B,Line.C,Line.R,Line.S,Line.A,h,L,D_eq]
  rfl

abbrev mass (p : ℕ → Params) (r : ℕ → ℝ) := fun i => scaleCube (p i) (r i)

theorem control (e : Sequence p C 1) (hr : Tendsto r atTop (𝓝 0))
    (hg : ∀ᶠ i in atTop, G (p i) (r i) = 0 ∧ D (p i) (r i) ≠ 0 ∧ 0 < mass p r i) :
    (model p).Control (seq r) (seq (mass p r)) ∧ Bdd (seq (mass p r)) := by
  have ha := Line.limits e hr
  have hb := ha.linear.abs
  have hc := ha.const.abs.sqrt
  norm_num at hb hc
  have hl : ∀ᶠ i in atTop, |mass p r i| ≤
      |Line.d (p i) (r i)|+|Line.j (p i) (r i)|+|h (p i) (r i)| := by
    filter_upwards [hg,hb.eventually_lt_const one_pos,hc.eventually_lt_const one_pos]
      with i hi hd hj
    rw [abs_of_pos hi.2.2,mass,Line.cube hi.2.1 hi.1]
    have hm := pow_le_pow_of_le_one (abs_nonneg _) hd.le (show 1 ≤ (3:ℕ) by decide)
    have hn := pow_le_pow_of_le_one (Real.sqrt_nonneg _) hj.le (show 2 ≤ (3:ℕ) by decide)
    rw [pow_one] at hm
    rw [Real.sq_sqrt (abs_nonneg _)] at hn
    exact max_le (by linarith [abs_nonneg (Line.j (p i) (r i)),abs_nonneg (h (p i) (r i))])
      (max_le (by linarith [abs_nonneg (Line.d (p i) (r i)),abs_nonneg (h (p i) (r i))])
        (le_add_of_nonneg_left (by positivity)))
  have hs : |seq (mass p r)| ≤ |seq (fun i => Line.d (p i) (r i))|+
      |seq (fun i => Line.j (p i) (r i))|+|seq (fun i => h (p i) (r i))| :=
    Hyperreal.ofSeq_le_ofSeq.mpr (hl.filter_mono Nat.hyperfilter_le_atTop)
  constructor
  · rwa [Model.Control,model_slope,model_intercept,model_h]
  exact Bdd.of_abs (hs.trans (le_abs_self _))
    (((seq_lim ha.linear.abs).add (seq_lim ha.const.abs)).add (seq_lim ha.height.abs)).bdd

end DH5.Window
end
