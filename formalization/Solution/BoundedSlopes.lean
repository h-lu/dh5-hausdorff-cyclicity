module

public import Solution.SmallDen

/-! ### Uniform upper bound at all finite limiting slopes -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

variable {ι : Type*} {l : Ultrafilter ι} {p : ι → Params} {C : ι → Orbit} {q a : ℝ}
  {c d : ι → ℝ} {x y : ℝ} {α s u : ι → ℝ} {b t r w : ℝ}

theorem bounded_slopes (h : Family l p C q a c d x y) (hq : q ∈ Ioo (0:ℝ) 1)
    (hα : Tendsto α l (𝓝 b))
    (he : 0 < x → ∀ᶠ i in l, gp (p i) (c i) = α i * P (p i) (c i))
    (hs : Tendsto s l (𝓝 t)) (hu : ∀ᶠ i in l, Hit (C i) (s i) (u i)) :
    ¬ Tendsto (fun i => score (p i) (α i) w (s i) (u i)) l atTop := by
  obtain ⟨r,hr⟩ := finite_limit_of_le ((hs.abs.const_mul 2).const_add 12)
    ((h.reg.and hu).mono fun _ hi => hi.1.hit hi.2)
  by_cases hd : r+(a+q*t) ≠ 0
  · exact score_bounded h.toCoeff hs (((h.lim_Z hα hs).sub ((hα.const_add 1).mul hr)).div
      (h.lim_den hs hr) hd)
  rw [not_ne_iff] at hd
  obtain ⟨n,hn⟩ := select_tail ((h.reg.and hu).mono fun _ hi =>
    support_exists hi.1.orbit hi.2.2)
  obtain ⟨z,hz⟩ := finite_limit (f := fun i => (n i).2)
    ((h.reg.and hn).mono fun _ hi => abs_snd hi.1.orbit.2 hi.1.small hi.2)
  have hode : ∀ᶠ i in l, u i * num (p i) (s i) (u i) + (n i).2 * den (p i) (s i) (u i) = 0 ∧
      den (p i) (s i) (u i) ≠ 0 :=
    ((hu.and hn).and h.reg).mono fun _ hi =>
      ⟨hi.1.1.ode hi.1.2,left_ne_zero_of_mul (hi.1.1.sign hi.2.orbit).ne'⟩
  have hr' := tendsto_nhds_unique_of_eventuallyEq
    ((hr.mul (h.lim_num hs hr)).add (hz.mul (h.lim_den hs hr))) tendsto_const_nhds
    (hode.mono fun _ hi => hi.1)
  rw [hd,mul_zero,add_zero] at hr'
  by_cases ht : r+t ≠ 0
  · have hr0 := (mul_eq_zero.mp hr').resolve_right ht
    have hxt : x = t := by
      apply mul_left_cancel₀ hq.1.ne'
      linarith only [hd,hr0,h.c_eq]
    have hx : 0 < x := h.c_range.1.lt_of_ne (by
      intro hz
      exact ht (by linarith only [hz,hxt,hr0]))
    exact lim_cancel h hq.1 hα (he hx) hs hr hz ht hode
  rw [not_ne_iff] at ht
  have hyt : t = y := by
    apply mul_left_cancel₀ (sub_pos.mpr hq.2).ne'
    linarith only [hd,ht,h.d_eq]
  subst t
  rcases Ultrafilter.eventually_or.mp ((hu.and h.reg).mono fun _ hi =>
      hi.1.cases_of_marked hi.2.orbit) with hp|hm
  · have hh := h.parallel_limit hs hr (hp.mono fun _ hi => hi.2)
    exact False.elim (by linarith only [hd,hh,hq.2])
  have hr0 : r = 0 := le_antisymm (le_of_tendsto hr (hm.mono fun _ hi => hi.1.le))
    (by linarith only [ht,h.d_range.2])
  have hy0 : y = 0 := by linarith only [hr0,ht]
  subst y
  subst r
  apply negative_branch h hq.1 hα hs hr
  filter_upwards [hm,h.reg] with i hi hj
  rw [hi.2]
  exact den_V hj.orbit _

end DH5.Chart
end
