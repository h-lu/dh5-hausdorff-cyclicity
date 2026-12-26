module

public import Solution.SkyExit

/-! ### Entry into the central region and flatness on the negative side -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane
variable {p : ℕ → Params} {c : ℕ → ℝ} {Γ : ℕ → Orbit} {M K : ℝ} (e : Along p Γ c)
include e

theorem Along.left (hm : 1000000 ≤ M) (hk : 1000000 ≤ K) :
    ∃ d, Family atTop p c Γ (-1) K (fun i => edge (p i) (c i) (Γ i) M) d := by
  have h₁ : 4 ≤ M := by linarith only [hm]
  have h₂ := e.shrink.const_mul K
  rw [mul_zero] at h₂
  have hx := e.far h₁
  have h₃ : ∀ᶠ i in atTop, ∃ d, Passage (p i) (c i) (-1) K (Γ i)
      (edge (p i) (c i) (Γ i) M) d := by
    filter_upwards [e.scales,e.scaled_edge hm,h₂.eventually_lt_const one_pos,
      hx.eventually (eventually_ge_atTop 1),
      e.lim.quad.abs.eventually_lt_const (by norm_num [tiny] : |(0:ℝ)| < tiny)]
      with i hi hw ha hb hp
    exact arrive (by norm_num) hk (e.seq.orbit i) hi hp.le
      (Sky.hit hi.root (e.seq.orbit i) M) (ha.trans_le hb) hw
  obtain ⟨d,hd⟩ := select_tail h₃
  exact ⟨d,e,le_rfl,hk,hd,e.shrink.div_atTop hx⟩

theorem Along.clock (hm : 4 ≤ M) {d : ℕ → Shot}
    (hf : Family atTop p c Γ (-1) K (fun i => edge (p i) (c i) (Γ i) M) d) :
    Tendsto (fun i => (p i).ε*(d i).T) atTop atTop := by
  obtain ⟨a,ha,hb⟩ := e.exit_gain hm
  apply hf.long.clock (ε := fun i => (p i).ε) ha (Eventually.of_forall e.seq.norm.1)
  filter_upwards [hf.passage,e.axis hm,hb] with i hi hx hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (e.seq.norm.1 i).le
  rw [← hi.ξ,Real.exp_le_exp] at hx
  exact hx.trans (le_sub_iff_add_le.mpr (add_le_of_nonpos_right
    (Real.log_nonpos hi.scale.pos.le (hi.scale.small.trans (by norm_num)))))

theorem Along.flat (hh : ∀ᶠ i in atTop, h (p i) (c i) < 0) :
    Tendsto (fun i => (p i).ε * Real.log (|h (p i) (c i)| / scaleCube (p i) (c i)))
      atTop atBot := by
  obtain ⟨d,hd⟩ := e.left (le_refl 1000000) (le_refl 1000000)
  have he := hd.long.flat (ε := fun i => (p i).ε) (e.clock (by norm_num) hd)
    (Eventually.of_forall e.seq.norm.1) (by simpa [coeff] using hh)
  apply he.congr'
  filter_upwards [e.scales] with i hi
  simp [coeff,hi.cube]

theorem Along.oneTest (hh : ∀ᶠ i in atTop, h (p i) (c i) < 0) : DH5.oneTest p := by
  refine ⟨c,e.lim.root,?_,e.flat hh⟩
  filter_upwards [e.simple,e.pos,hh] with i hi hp hn
  exact ⟨hi.1,by rw [Chart.deriv_G]; exact hi.2.1.ne',hi.2.2.1,hi.2.2.2.1,
    hi.2.2.2.2.ne',hn,hp⟩

end DH5.Line
end
