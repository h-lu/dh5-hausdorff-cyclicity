module

public import Solution.LaneHeight

/-! ### Dominance of time over logarithmic distance in long passages -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

namespace Flight
variable {q : Data} {u T t : ℝ} {r w : ℝ → ℝ} (e : Flight q u T r w)
include e

theorem speed_bound {η : ℝ} (hs : t ∈ Icc 0 T) (hη : η ≤ 1/2)
    (hp : |q.p| ≤ η) (hd : u*v (r t) ≤ η) :
    -14*η ≤ -V q (r t) (w t)-20*W q (r t) (w t) := by
  have h₀ := e.strip _ hs
  have hh := (e.basic.inhom hd hη).1
  have hv := (e.basic.drift hd (hη.trans (by norm_num))).1
  have hy := (le_abs_self _).trans (h₀.shrink.trans
    (by norm_num [tiny] : 42*tiny ≤ 1/2))
  have hm : W q (r t) (w t) ≤ -w t/2+η^2 := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_right hy h₀.pos.le,(le_abs_self _).trans hh]
  have hδ := (abs_nonneg _).trans hp
  unfold V
  linarith only [hm,(le_abs_self _).trans hv,hp,hδ,h₀.pos,
    (le_abs_self _).trans h₀.linear.1,(le_abs_self _).trans h₀.quadratic.1,
    mul_le_mul_of_nonneg_left hη hδ]

theorem travel {η : ℝ} (ha : 0 < η) (hη : η ≤ 1/2)
    (hp : |q.p| ≤ η) (hd : u*v (r 0) < η) (ht : η < u*v (r T)) :
    r 0-Real.log u ≤ 14*η*T+1-Real.log η := by
  let b := Real.log u-Real.log η
  have hu := e.basic.pos
  have eq (s : ℝ) : Real.log (u*v (r s)) = Real.log u-r s := by
    rw [Real.log_mul hu.ne' (vp _).ne',v,Real.log_exp]; ring
  have h₁ := Real.log_lt_log (mul_pos hu (vp _)) hd
  have h₂ := Real.log_lt_log ha ht
  rw [eq] at h₁ h₂
  have hl : b < r 0 := by unfold b; linarith only [h₁]
  have hr : r T < b := by unfold b; linarith only [h₂]
  let X := fun t => r (max 0 (min t T))
  have hc : Continuous X :=
    ContinuousOn.comp_continuous (s := Icc 0 T) (f := fun t => max 0 (min t T)) (g := r)
      (fun _ h => (e.dr h).continuousAt.continuousWithinAt) (by fun_prop)
      (fun _ => ⟨le_max_left _ _,max_le e.duration.le (min_le_right _ _)⟩)
  have hx (t) (h : t ∈ Icc 0 T) : X t = r t := by dsimp [X]; rw [min_eq_left h.2,max_eq_right h.1]
  obtain ⟨s,hs,hb,hc'⟩ := first_below hc (b := b) (T := T)
    (by rw [hx _ (left_mem_Icc.mpr e.duration.le)]; exact hl) e.duration.le
    (by rw [hx _ (right_mem_Icc.mpr e.duration.le)]; exact hr)
  have hst : s ≤ T := le_of_not_gt fun hi =>
    (hc' T ⟨e.duration.le,hi⟩).not_ge ((hx T (right_mem_Icc.mpr e.duration.le)).le.trans hr.le)
  rw [hx _ ⟨hs.le,hst⟩] at hb
  have hv (t) (hi : t ∈ Icc 0 s) : t ∈ Icc 0 T := ⟨hi.1,hi.2.trans hst⟩
  have hm (t) (hi : t ∈ Icc 0 s) : u*v (r t) ≤ η := by
    have hi' : b ≤ r t := by
      rcases hi.2.eq_or_lt with ht'|ht'
      · rw [ht',hb]
      exact (hc' t ⟨hi.1,ht'⟩).le.trans_eq (hx _ (hv _ hi))
    rw [← Real.log_le_log_iff (mul_pos hu (vp _)) ha,eq]
    unfold b at hi'; linarith only [hi']
  have hk := Sky.rise hs.le (fun t hi =>
    (e.dr (hv t hi)).sub ((e.dw (hv t hi)).const_mul 20))
    (fun t hi => e.speed_bound (hv t hi) hη hp (hm _ hi))
  simp only [Pi.sub_apply,sub_zero] at hk
  have hw := (e.strip _ (left_mem_Icc.mpr e.duration.le)).slim
  unfold tiny at hw
  unfold b at hb
  linarith only [hb,hk,hw,(e.strip s ⟨hs.le,hst⟩).pos,mul_le_mul_of_nonneg_left hst ha.le]

end Flight

structure Long (l : Filter ℕ) (q : ℕ → Data) (u T : ℕ → ℝ) (r w : ℕ → ℝ → ℝ)
    (K : ℝ) : Prop where
  flight : ∀ᶠ i in l, Flight (q i) (u i) (T i) (r i) (w i)
  drift : Tendsto (fun i => (q i).p) l (𝓝 0)
  start : Tendsto (fun i => u i*v (r i 0)) l (𝓝 0)
  scale : 0 < K
  finish : ∀ᶠ i in l, Real.exp (r i (T i)) = K*u i

end DH5.Line.Lane
end
