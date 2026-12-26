module

public import Solution.OutLaunch

/-! ### Starting at a vertical section after a central turn -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}

def location (P : ℕ → Params) (r : ℕ → ℝ) (K : ℝ) (i : ℕ) :=
  Real.log (unit (P i) (r i)*K)

theorem vertical_start (s : Core.Series l P r Ω b A H Z k) (e : Port l P r Ω M R)
    (h : ¬ Core.Regular b A H) :
    ∀ᶠ K in atTop, Start l P r Ω M R (M⁻¹) (location P r K) := by
  filter_upwards [s.shape.quadratic h,eventually_gt_atTop 0] with K hk hp
  have h₁ : M⁻¹ < Z K/K^2 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hk.1,mul_le_mul_of_nonneg_right
      (e.narrow.trans (by norm_num [tiny] : tiny ≤ 1/16)) (sq_nonneg K),sq_pos_of_pos hp]
  have h₂ : Z K/K^2 < 3 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hk.2.1,sq_pos_of_pos hp]
  have hu := (s.seq.shrink.mono_left s.le).mul_const K
  rw [zero_mul] at hu
  have ht := ((s.lz K).mul (hu.const_add 1)).div_const (K^2)
  rw [add_zero,mul_one] at ht
  refine ⟨e,e.α,le_rfl,?_⟩
  filter_upwards [e.over K,s.core K,ht.eventually_const_lt h₁,ht.eventually_lt_const h₂,
    hu.eventually_lt_const (by norm_num : (0:ℝ)<1/10),
    (e.seq.lim.height.mono_left e.le).eventually_const_lt (by norm_num : (-1:ℝ)<0)]
    with i hi hh hl hr hq hs
  have hx := mul_pos hh.scale.pos hp
  obtain ⟨ha,he⟩ := overlap hp hh
  have hw : 3 ≤ slant M⁻¹ (DH5.h (P i) (r i)) (location P r K i) := by
    have hv : 10 ≤ v (location P r K i) := by
      rw [location,v,Real.exp_neg,Real.exp_log hx,← one_div,le_div_iff₀ hx]
      linarith only [hq]
    have hm : 1/2 ≤ 1+M⁻¹*DH5.h (P i) (r i) := by
      linarith only [mul_le_mul_of_nonneg_left hs.le e.α.le,
        e.narrow.trans (by norm_num [tiny] : tiny ≤ 1/2)]
    unfold slant
    have hv' := vp (location P r K i)
    have hu' : 3 ≤ M⁻¹+(1+M⁻¹*DH5.h (P i) (r i))*v (location P r K i) := by
      linarith only [e.α,mul_le_mul hm hv (by norm_num) (by linarith only [hm])]
    exact hu'.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 3).trans hu')
      (le_add_of_nonneg_right hv'.le))
  exact ⟨(Real.log_lt_iff_lt_exp hx).mpr hi,ha,⟨hl.le.trans_eq he.symm,he.trans_le hr.le⟩,
    (he.trans_le hr.le).trans hw⟩

theorem ready (e : Start l P r Ω M R M⁻¹ a)
    (hh : ∀ᶠ i in l, curve P r Ω i (a i) = M⁻¹)
    (ht : Tendsto (fun i => unit (P i) (r i)/Real.exp (a i)) l (𝓝 0)) :
    Ready l P r Ω (fun i => point (P i) (r i) 1 (a i) M⁻¹) := by
  have hz := e.seq.simple.filter_mono e.le
  refine ⟨e.seq,e.le,?_,?_,?_,ht.congr' ?_⟩
  · filter_upwards [e.launch,hh] with i hi he
    rw [← he]
    exact hi.2.1.hit
  · filter_upwards [hz] with i hi
    rw [(coordinates hi _ _ _).1,one_mul]; exact Real.exp_pos _
  · filter_upwards [hz] with i hi
    rw [scaled,logX,(coordinates hi _ _ _).1,one_mul,one_mul,Real.log_exp,
      (coordinates hi _ _ _).2,mul_div_cancel_left₀ _ (ρp _).ne']
    linarith only [e.toPort.narrow,show 0 < tiny by norm_num [tiny]]
  filter_upwards [hz] with i hi
  rw [(coordinates hi _ _ _).1,one_mul]

end DH5.Line.Outward
end
