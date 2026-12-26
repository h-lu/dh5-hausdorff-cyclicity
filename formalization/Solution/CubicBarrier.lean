module

public import Solution.IncomingStart

/-! ### Propagation of an upper barrier expressed by a power of the cubic -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart

variable {p : Params} {C : Orbit} {η t : ℝ} {N : ℕ}

theorem cubic_step {v u q g m : ℝ} (hn : 0 < N) (ht : 0 < t)
    (hq : 0 < q) (hq' : q ≤ 1) (hg : (N:ℝ)*g ≤ t/4)
    (hm : m ≤ 2) (he : v = q^N) (hu : t*v < u*(m*v+q)) (hp : 0 < m*v+q) :
    (N:ℝ)*q^(N-1)*g < u := by
  have hv : 0 < v := he.symm ▸ pow_pos hq _
  have hv' : v ≤ q := he ▸ pow_le_of_le_one hq.le hq' hn.ne'
  have hh : m*v+q ≤ 3*q := by linarith only [hv',mul_le_mul_of_nonneg_right hm hv.le]
  apply lt_of_mul_lt_mul_right _ hp.le
  refine lt_of_le_of_lt ?_ hu
  calc
    _ = ((N:ℝ)*g)*(q^(N-1)*(m*v+q)) := by ring
    _ ≤ t/4*(q^(N-1)*(3*q)) := mul_le_mul hg (by gcongr) (by positivity) (by positivity)
    _ = 3/4*(t*v) := by
      have he' : q^(N-1)*q = v := by rw [← pow_succ,Nat.sub_add_cancel hn,he]
      linear_combination 3/4*t*he'
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)

theorem Incoming.gp_bound (h : Incoming p C η) (ht : t ∈ Icc (0:ℝ) 1)
    (hm : μ p ≤ η/4*t) : gp p (-t) ≤ 2*η*t := by
  have h₀ := ht.1
  have h₁ := (le_abs_self _).trans ((a₁ p).trans hm)
  have h₂ := mul_le_mul_of_nonneg_right (neg_le_abs p.a₂ |>.trans h.quad) h₀
  have h₃ := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right h.delta.le ht.2).trans h.delta_le) h₀
  unfold gp
  linarith only [h₁,h₂,h₃,mul_nonneg h.pos.le h₀]

theorem Incoming.cubic_barrier (h : Incoming p C η) (hn : 0 < N)
    (hs : 8*N*η ≤ 1) (h₀ : G p (-1) < 0) (h₁ : V C (-1) < (-G p (-1))^N)
    (ht : t ∈ Icc (0:ℝ) 1) (hm : μ p ≤ η/4*t) :
    G p (-t) < 0 ∧ V C (-t) < (-G p (-t))^N := by
  let q := fun z => max (-G p (-z)) 0
  have he (z : ℝ) (hz : V C (-z) - (q z)^N = 0 ∨ V C (-z) - (q z)^N < 0) :
      0 < -G p (-z) := by
    by_contra! hu
    simp only [q,max_eq_right hu,zero_pow hn.ne',sub_zero] at hz
    exact (pos_V h.orbit.2 _).not_ge (hz.elim Eq.le LT.lt.le)
  have hh : V C (-t) - (q t)^N < 0 := by
    apply barrier_from_right (f := fun z => V C (-z) - (q z)^N) ht.2
    · have hc := (lower h.orbit).continuous
      unfold q G; fun_prop
    · simpa only [q,max_eq_left (neg_nonneg.mpr h₀.le),sub_neg] using h₁
    intro z hz hev
    have hq := he z (.inl hev)
    have heq : q =ᶠ[𝓝 z] fun s => -G p (-s) := by
      have hc : Continuous (fun s => -G p (-s)) := by unfold G; fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hq)] with s hi
      exact max_eq_left (le_of_lt hi)
    have hg : HasDerivAt (G p) (gp p (-z)) (-z) := by
      rw [← deriv_G]
      exact (show DifferentiableAt ℝ (G p) (-z) by unfold G; fun_prop).hasDerivAt
    have hd : HasDerivAt q (gp p (-z)) z := by
      apply HasDerivAt.congr_of_eventuallyEq _ heq
      simpa using! (hg.comp z (hasDerivAt_id' z).neg).neg
    refine ⟨_,(backward_deriv h.orbit z).sub (hd.pow N),sub_pos.mpr ?_⟩
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hz.1,hz.2.le⟩
    have ha := hm.trans (mul_le_mul_of_nonneg_left hz.1 (div_nonneg h.pos.le (by norm_num)))
    have hp : 0 < z := lt_of_le_of_ne hz'.1 (by
      rintro rfl
      simp only [mul_zero] at ha
      exact h.mu_pos.not_ge ha)
    obtain ⟨hM,hG⟩ := h.cubic hz' ha
    rw [heq.eq_of_nhds] at hev ⊢
    refine cubic_step hn hp hq ?_ ?_ hM (sub_eq_zero.mp hev)
      (by rw [← sub_eq_add_neg] at *; exact slow h.orbit hp.le h.delta.le)
      (backward_pos h.orbit _)
    · have hx := pow_le_pow_left₀ hz'.1 hz'.2 2
      exact (neg_le_abs _).trans (hG.trans ((mul_le_mul_of_nonneg_left hx h.pos.le).trans
        (by linarith only [h.small])))
    linarith only [mul_le_mul_of_nonneg_left (h.gp_bound hz' ha) (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_right hs hp.le]
  have hg := he t (.inr hh)
  exact ⟨neg_pos.mp hg,by simpa only [q,max_eq_left hg.le,sub_neg] using hh⟩

end DH5.Infinity
end
