module

public import Solution.SkyWeight

/-! ### Both upper jets with the error weighted by the incoming abscissa -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

abbrev rise (p : ℕ → Params) (c : ℕ → ℝ) (M : ℝ) (i : ℕ) :=
  up (p i) (c i) M

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {M : ℝ} (e : Along p Γ c)
include e

theorem Along.up_close (hm : 4 ≤ M) :
    Close (width p c Γ 1 M) (fun i => deriv (rise p c M i) (loc p c Γ 1 M i))
      (fun i => bend (rise p c M i) (loc p c Γ 1 M i)) := by
  have hM : 0 < M := by linarith only [hm]
  let r := fun i => Real.exp (entry p c Γ M i)
  have hp (i) : 0 < r i := Real.exp_pos _
  obtain ⟨δ,hδ,hz⟩ := e.zones hm
  have h₁ : ∀ᶠ i in atTop, 256*δ ≤ r i := hz.mono fun _ hi => hi.initial
  have hd := mul_pos (by norm_num : (0:ℝ) < 256) hδ
  obtain ⟨a,ha,hr⟩ := e.right_pos hm
  have hr' : ∀ᶠ i in atTop, 0 < width p c Γ 1 M i := hr.mono fun _ hi => ha.trans_le hi
  have hl := (e.enormous hm).eventually (eventually_gt_atTop 0)
  have h₂ : Close r
      (fun i => deriv (fwd (p i) (c i) M) (loc p c Γ 1 M i))
      (fun i => bend (fwd (p i) (c i) M) (loc p c Γ 1 M i)) := by
    have hf (s : ℝ) := e.lim.height.const_mul s
    constructor
    · simpa only [mul_zero] using (hf (-M⁻¹)).congr'
        (hr'.mono fun _ hi => (fwd_jet hM hi).2.2.1.symm)
    simpa only [mul_zero] using (hf M⁻¹).congr' (hr'.mono fun _ hi => (fwd_jet hM hi).2.2.2.symm)
  have h₃ : Close r
      (fun i => deriv (Sky.out (p i) (c i) M) (entry p c Γ M i))
      (fun i => bend (Sky.out (p i) (c i) M) (entry p c Γ M i)) :=
    ⟨(Sky.jets e hm).1,(Sky.jets e hm).2⟩
  have h₄ : Close (width p c Γ (-1) M)
      (fun i => deriv (bwd (p i) (c i) M) (leave p c Γ M i))
      (fun i => bend (bwd (p i) (c i) M) (leave p c Γ M i)) := by
    refine ⟨?_,e.lim.height.congr' (hl.mono fun _ hi => (bwd_jet hM hi).2.2.2.symm)⟩
    have hh := e.lim.height.neg
    rw [neg_zero] at hh
    exact hh.congr' (hl.mono fun _ hi => (bwd_jet hM hi).2.2.1.symm)
  have h₅ : Tendsto (fun i => width p c Γ 1 M i/r i) atTop (𝓝 M) := by
    have ht : Tendsto (fun i => h (p i) (c i)/r i) atTop (𝓝 0) := by
      have hx := (e.lim.height.abs.div_const (256*δ))
      rw [abs_zero,zero_div] at hx
      apply abs_bound_zero hx
      filter_upwards [h₁] with i hi
      rw [abs_div,abs_of_pos (hp _)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hd hi
    have hh := ht.const_sub M
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards with i
    rw [width,(sizes _ _ _ _).1,sub_div,mul_div_cancel_right₀ _ (hp _).ne']
  have hh := (((h₄.change (e.ratio hm) hl).comp h₃ hd h₁).comp h₂ hd h₁).change h₅
    (Eventually.of_forall hp)
  have hs := ((e.simple.and hr').and hl).mono fun i hi =>
    (up_link hi.1.1 (e.seq.orbit i) hM hi.1.2 hi.2).2.2.2
  refine ⟨hh.first.congr' ?_,hh.second.congr' ?_⟩
  · filter_upwards [hs] with i hi
    rw [rise,loc,hi.1]
  filter_upwards [hs] with i hi
  rw [rise,loc,hi.2]

theorem Along.up_plain (hm : 4 ≤ M) :
    Tendsto (fun i => deriv (rise p c M i) (loc p c Γ 1 M i)) atTop (𝓝 1) ∧
    Tendsto (fun i => bend (rise p c M i) (loc p c Γ 1 M i)) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hz⟩ := e.right_pos hm
  exact (e.up_close hm).plain hδ hz

end DH5.Line
end
