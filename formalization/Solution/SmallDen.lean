module

public import Solution.Integrand

/-! ### Compact slopes and possible zeros of the limiting denominator -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

variable {ι : Type*} {l : Filter ι} {p : ι → Params} {C : ι → Orbit} {q a : ℝ}
  {c d : ι → ℝ} {x y : ℝ} {α s u : ι → ℝ} {b t r w : ℝ}

theorem Family.parallel_limit [l.NeBot] (h : Family l p C q a c d x y)
    (hs : Tendsto s l (𝓝 y)) (hu : Tendsto u l (𝓝 r))
    (he : ∀ᶠ i in l, u i = U (C i) (s i)) :
    1-q ≤ r+(a+q*y) := by
  have hd : Tendsto (fun i => U (C i) (d i)) l (𝓝 r) := by
    apply tendsto_sum_zero hu
    apply abs_bound_zero (f := fun i => 2 * |d i-s i|)
    · simpa using! (h.lim_d.sub hs).abs.const_mul 2
    filter_upwards [he,h.reg] with i hi hr
    rw [hi]
    exact hr.lip _ _
  have hv := h.lim_curv h.lim_d hd h.d_eq
  refine sub_nonpos.mp (le_of_tendsto hv ?_)
  filter_upwards [h.reg,h.dh] with i hi hj
  exact curv_nonpos hi.orbit hj

theorem lim_cancel [l.NeBot] {v : ι → ℝ} {z : ℝ}
    (h : Family l p C q a c d x y) (hq : 0 < q) (hα : Tendsto α l (𝓝 b))
    (he : ∀ᶠ i in l, gp (p i) (c i) = α i * P (p i) (c i))
    (hs : Tendsto s l (𝓝 t)) (hu : Tendsto u l (𝓝 r)) (hv : Tendsto v l (𝓝 z))
    (ht : r+t ≠ 0)
    (hn : ∀ᶠ i in l, u i * num (p i) (s i) (u i) + v i * den (p i) (s i) (u i) = 0 ∧
      den (p i) (s i) (u i) ≠ 0) :
    ¬ Tendsto (fun i => score (p i) (α i) w (s i) (u i)) l atTop := by
  have hm : Tendsto (fun i => u i / den (p i) (s i) (u i)) l (𝓝 (-z/(r+t))) := by
    apply (hv.neg.div (h.lim_num hs hu) ht).congr'
    filter_upwards [hn,(h.lim_num hs hu).eventually_ne ht] with i hi hn'
    exact (div_eq_div_iff hn' hi.2).mpr (by linarith only [hi.1])
  have hf := h.lim_fac hq.ne' hα h.lim_c hs
  have hl := (hf.mul ((tendsto_const_nhds (x := (1:ℝ))).sub ((h.lim_M hs).mul hm))).sub
    ((hα.const_add 1).mul hm)
  apply score_bounded h.toCoeff hs
  apply hl.congr'
  filter_upwards [h.cg,he,(h.lim_gs h.lim_c hs).eventually_ne hq.ne',hn] with i hi hj hk hn'
  exact (value_factored hi hj hk hn'.2).symm

theorem negative_branch [l.NeBot] (h : Family l p C q a c d x y) (hq : 0 < q)
    (hα : Tendsto α l (𝓝 b)) (hs : Tendsto s l (𝓝 0)) (hu : Tendsto u l (𝓝 0))
    (hd : ∀ᶠ i in l, den (p i) (s i) (u i) < 0) :
    ¬ Tendsto (fun i => score (p i) (α i) w (s i) (u i)) l atTop := by
  have hh := (h.lim_Z hα hs).sub ((hα.const_add 1).mul hu)
  simp only [mul_zero,sub_zero] at hh
  have he := ((hs.pow 2).const_add 1).mul ((tendsto_const_nhds (x := w)).div
    (h.lim_M hs) one_ne_zero)
  intro htop
  apply not_tendsto_atTop_of_tendsto_nhds he
  apply tendsto_atTop_mono' _ _ htop
  filter_upwards [hd,hh.eventually_const_lt hq] with i hi hj
  exact mul_le_mul_of_nonneg_left (add_le_of_nonpos_left
    (div_nonpos_of_nonneg_of_nonpos hj.le hi.le)) (by positivity)

end DH5.Chart
end
