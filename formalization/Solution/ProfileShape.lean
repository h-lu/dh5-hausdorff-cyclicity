module

public import Solution.Profile

/-! ### Shape constraints at the two limiting slopes -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart.Profile

variable {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → Params} {C : ι → Orbit}
    {u v : ℝ → ℝ} {q t : ℝ}

theorem tangent_U (h : Profile l p C q u v) (ht : u t+q*t ≠ 0) :
    let d := -(u t*(u t+t))/(u t+q*t)
    d ∈ Icc (-1:ℝ) 0 ∧ ∀ r, u t + d*(r-t) ≤ u r := by
  have hd := h.lim_F (t := t) tendsto_const_nhds ht
  have hv := h.reg.mono fun _ hi => bound_U hi.orbit t
  have hl := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := (-1:ℝ))).sub h.small)
    hd (hv.mono fun _ hi => hi.1)
  rw [sub_zero] at hl
  refine ⟨⟨hl,le_of_tendsto_of_tendsto hd h.small (hv.mono fun _ hi => hi.2)⟩,fun r => ?_⟩
  exact le_of_tendsto_of_tendsto ((h.right t).add (hd.mul_const (r-t))) (h.right r)
    (h.reg.mono fun _ hi => upper hi.orbit t r)

theorem tangent_V (h : Profile l p C q u v) (ht : -v t+q*t ≠ 0) :
    let d := -(-(-v t*(-v t+t))/(-v t+q*t))
    d ∈ Icc (0:ℝ) 1 ∧ ∀ r, v t + d*(r-t) ≤ v r := by
  have hd := h.lim_rhs (t := t) tendsto_const_nhds ht
  have hv := h.reg.mono fun _ hi => bound_V hi.orbit t
  have hl := le_of_tendsto_of_tendsto h.small.neg hd (hv.mono fun _ hi => hi.1)
  have hu := le_of_tendsto_of_tendsto hd (h.small.const_add 1) (hv.mono fun _ hi => hi.2)
  rw [neg_zero] at hl
  rw [add_zero] at hu
  refine ⟨⟨hl,hu⟩,fun r => ?_⟩
  exact le_of_tendsto_of_tendsto ((h.left t).add (hd.mul_const (r-t))) (h.left r)
    (h.reg.mono fun _ hi => lower hi.orbit t r)

theorem zero_left_tangent (h : Profile l p C 0 u v) (ht : 0 < v t) :
    t-v t ∈ Icc (0:ℝ) 1 ∧ ∀ r, v t + (t-v t)*(r-t) ≤ v r := by
  have he := h.tangent_V (show -v t+0*t ≠ 0 by simpa using ht.ne')
  simp only [zero_mul,add_zero] at he
  rwa [show -(-(-v t*(-v t+t)) / -v t) = t-v t by field_simp; ring] at he

theorem one_right_tangent (h : Profile l p C 1 u v) (ht : 0 < u t+t) :
    -u t ∈ Icc (-1:ℝ) 0 ∧ ∀ r, u t - u t*(r-t) ≤ u r := by
  have he := h.tangent_U (show u t+1*t ≠ 0 by simpa using ht.ne')
  simp only [one_mul,neg_div, mul_div_cancel_right₀ _ ht.ne',neg_mul,← sub_eq_add_neg] at he
  exact he

theorem one_left (h : Profile l p C 1 u v) (t : ℝ) : v t = max t 0 := by
  have hl : t ≤ v t := by linarith only [(h.angular t).2]
  have h₀ := (h.nonneg t).2
  refine le_antisymm ?_ (max_le hl h₀)
  by_contra! hn
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  have hh := (h.tangent_V (show -v t+1*t ≠ 0 by linarith only [ha])).1.1
  rw [one_mul,neg_div,neg_neg,mul_div_cancel_right₀ _ (show -v t + t ≠ 0 by linarith only [ha])] at hh
  linarith only [hh,hb]

theorem zero_barrier {p : ℕ → Params} {C : ℕ → Orbit} {l : Ultrafilter ℕ}
    (hs : Sequence p C 0) (hl : ↑l ≤ (atTop : Filter ℕ)) (h : Profile l p C 0 u v)
    (s : ℝ) : 1-s ≤ u s ∧ s-1 ≤ v s := by
  obtain ⟨c,hc,hc'⟩ := hs.root_L
  have hd := (hs.lim_D (Or.inl rfl) hc).mono_left hl
  have hm := h.lim_M (hc.mono_left hl)
  have hx := (hd.mul ((tendsto_const_nhds (x := s)).sub (hc.mono_left hl))).div hm one_ne_zero
  rw [zero_add,one_mul,div_one] at hx
  have ha : 0 ≤ u s+(s-1) := by
    apply ge_of_tendsto ((h.right s).add hx)
    filter_upwards [hc'.filter_mono hl] with i hi
    have hu := (hs.orbit i).2
    exact (pos_of_mul_pos_right (Line.chart_barrier (hs.orbit i) hi.2.2.2.2.ne'
      (Or.inr hi.2.1) (hit_U hu s)) (pos_U hu s).le).le
  have hb : -v s+(s-1) ≤ 0 := by
    apply le_of_tendsto ((h.left s).neg.add hx)
    filter_upwards [hc'.filter_mono hl] with i hi
    have hu := (hs.orbit i).2
    exact (neg_of_mul_pos_right (Line.chart_barrier (hs.orbit i) hi.2.2.2.2.ne'
      (Or.inr hi.2.1) (hit_V hu s)) (neg_nonpos.mpr (pos_V hu s).le)).le
  constructor <;> linarith only [ha,hb]

theorem zero_right (h : Profile l p C 0 u v) (hl : 1-t ≤ u t) : u t = max (1-t) 0 := by
  refine le_antisymm ?_ (max_le hl (h.nonneg t).1)
  by_contra! hn
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  have hh := (h.tangent_U (show u t+0*t ≠ 0 by simpa using hb.ne')).1.1
  rw [zero_mul,add_zero,neg_div,mul_div_cancel_left₀ _ hb.ne'] at hh
  linarith only [ha,hh]

end DH5.Chart.Profile
end
