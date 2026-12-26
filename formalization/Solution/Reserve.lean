module

public import Solution.Through

/-! ### A positive section with a reserve interval of small heights -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Track

variable {p : ℕ → Params} {C : ℕ → Orbit} {b t : ℕ → ℝ}
  {d : ℕ → Shot} {z : ℕ → ℝ → ℝ}

theorem IncomingData.reserve (h : IncomingData p C b t d z) :
    ∃ u : ℕ → ℝ, IncomingData p C b u d z ∧ ∀ᶠ i in atTop,
      4*u i < 1 ∧ V (C i) (4*u i) ≤ μ (p i)^8 := by
  let u := fun i => t i/4
  have hu : Tendsto u atTop (𝓝 0) := by simpa [u] using! h.edge.div_const 4
  have hr : Tendsto (fun i => μ (p i)/u i) atTop (𝓝 0) := by
    have hh := h.ratio.mul_const 4
    rw [zero_mul] at hh
    exact hh.congr' (Eventually.of_forall fun i => by dsimp [u]; ring)
  have ha : ∀ᶠ i in atTop, V (C i) 0 ≤ μ (p i)^8 := by
    have hv := flat h.bad.toSequence (K := 0) le_rfl 8
    simp only [zero_mul,neg_zero] at hv
    filter_upwards [hv.eventually_lt_const one_pos,mu_positive h.bad.toSequence] with i hi hj
    rw [div_lt_iff₀ (by positivity),one_mul] at hi
    exact hi.le
  refine ⟨u,⟨h.bad,h.right,h.top,h.leg,h.speed,h.curve,hu,hr,?_⟩,?_⟩
  · filter_upwards [h.bounds,ha] with i hi hj
    have ht : u i ≤ t i := by unfold u; linarith only [hi.pos]
    have hh := lower (h.bad.orbit i)
    have hx := hh (u i) 0
    have hy := hh (u i) (t i)
    refine ⟨ht.trans_lt hi.short,div_pos hi.pos (by norm_num),
      fun s hs => hi.sign s ⟨hs.1,hs.2.trans ht⟩,?_⟩
    unfold u at *
    linarith only [hx,hy,hj,hi.height]
  filter_upwards [h.bounds] with i hi
  rw [show 4*u i = t i by unfold u; ring]
  exact ⟨hi.short,hi.height⟩

theorem v_two (h : Sequence p C 0) :
    ∀ᶠ i in atTop, 1/2 < V (C i) 2 := by
  apply all_ultra
  intro l hl
  obtain ⟨u,v,hv⟩ := select_profile h (Or.inl rfl) hl
  have ht := (hv.zero_barrier h hl 2).2
  exact (hv.left _).eventually_const_lt (by linarith only [ht])

end DH5.Infinity
end
