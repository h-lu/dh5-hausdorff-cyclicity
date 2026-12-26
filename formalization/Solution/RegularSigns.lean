module

public import Solution.RegularDrift

/-! ### Endpoint inequalities in the projected coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

abbrev speed (p : ℕ → Params) (c : ℕ → ℝ) (σ : ℝ) (y : ℕ → ℝ → ℝ) (i : ℕ) :=
  Lane.P (cfg p c σ i) (y i 0)
abbrev boundV (p : ℕ → Params) (c : ℕ → ℝ) (Y : ℕ → ℝ → ℝ) (i : ℕ) :=
  -(1.2*(scale p c i^2*v (Y i 0)^2)) ≤ Line.d (p i) (c i)*v (Y i 0)

theorem speed_pos {q : Data} {μ K ω x D : ℝ} {d : Shot} {g y : ℝ → ℝ}
    (e : Estimate q μ K ω d g x y D) : 0 < Lane.P q (y 0) :=
  e.sh.positive (left_mem_Icc.mpr e.sh.duration.le)

namespace Complete
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}
    {y Y : ℕ → ℝ → ℝ} {D E : ℕ → ℝ}
variable (e : Complete l p c Γ z k K M B j x d t f g u y Y D E)
include e

theorem small_p : ∀ᶠ i in l, |A (p i) (c i)| ≤ 1/10 :=
  ((e.seq.lim.quad.mono_left e.le).abs.eventually_lt_const
    (by norm_num : |(0:ℝ)| < 1/10)).mono fun _ h => h.le

theorem small_b {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, |curv u x i| *D i ≤ a := by
  have h := e.velocity_left.const_mul B
  rw [mul_zero] at h
  filter_upwards [e.jets,e.neg,h.eventually_lt_const ha] with i hi hj hk
  exact (mul_le_mul_of_nonneg_right hi.2.2.2 hj.dpos.le).trans hk.le

theorem comparable : ∀ᶠ i in l, D i ≤ 3*E i := by
  filter_upwards [e.inequality,e.neg,e.pos,e.jets,e.tolerance,e.small_p,
    e.small_b (by norm_num [cap] : 0 < cap)] with i hi hn hp hl ht ha hb
  exact hi.comparable hn.dpos hp.dpos ha (ht.2.1.trans e.small) hl.2.1 hb

theorem endpoints : ∀ᶠ i in l,
    speed p c (-1) y i ≤ 5*speed p c 1 Y i ∧
    E i*speed p c (-1) y i ≤ 2*speed p c 1 Y i*D i := by
  filter_upwards [e.neg,e.pos,e.comparable] with i hn hp hc
  exact ratio_drift (speed_pos hn) (speed_pos hp) e.small hc hn.rel hp.rel

theorem bounded_end {δ : ℝ} (hd : 1000000000000*M⁻¹ ≤ δ)
    (hl : ∀ᶠ i in l, vel u x i ≤ 1-δ) :
    ∀ᶠ i in l, boundV p c Y i := by
  filter_upwards [e.inequality,e.neg,e.pos,e.jets,e.tolerance,e.small_p,
    e.small_b e.wp,hl,e.unit_j] with i h hn hp hu ht ha hb hl' hj
  have hd' := h.strict hn.dpos hp.dpos ha ht.2.1 ht.1.le hd hu.1.le hl' hb
  have hh := strict_drift hp.dpos (speed_pos hn) (speed_pos hp) hd e.wp hd' hn.rel hp.rel e.small
  simp only [Lane.P,cfg,coeff,neg_one_mul,one_mul,hj] at hh
  unfold boundV scale
  by_cases hs : 0 ≤ Line.d (p i) (c i)
  · exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg hs (vp _).le)
  linarith only [hh,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (vp (y i 0)).le,
    mul_nonneg (sq_nonneg (scale p c i)) (sq_nonneg (v (y i 0))),
    mul_nonneg (sq_nonneg (scale p c i)) (sq_nonneg (v (Y i 0)))]

theorem far_end (hx : Tendsto x l atTop)
    (hu : ∀ᶠ i in l, vel u x i ≤ 1+0.001*v (x i) ∧ |curv u x i| ≤ v (x i)) :
    ∀ᶠ i in l, boundV p c Y i := by
  have ht : Tendsto (fun i => v (x i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hx)
  filter_upwards [e.inequality,e.neg,e.pos,e.tolerance,e.small_p,e.comparable,e.unit_j,
    hu,ht.eventually_lt_const e.wp,e.gap.eventually
      (eventually_ge_atTop (Real.log 100000000)),
    (e.seq.lim.cross.mono_left e.le).eventually_const_lt (by norm_num : (1.9:ℝ) < 2)]
      with i h hn hp hz ha he hj hu' ht' hg hb
  have hω := ht'.le.trans e.small
  have hx' : θ (x i) = v (x i) := min_eq_right (hω.trans (by norm_num [cap]))
  have h₁ : 100000000*θ (left p c Γ M i) ≤ θ (x i) := by
    rw [hx']
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 100000000))
    rw [v,v,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub,← Real.log_le_iff_le_exp
      (by norm_num : (0:ℝ)<100000000)]
    linarith only [show Real.log 100000000 ≤ left p c Γ M i-x i from hg]
  have h₂ := hp.under (by simpa [cfg,coeff] using hb.le) (hx' ▸ ht'.le)
  have h₃ : tol p c x M i ≤ θ (x i)*cap+offset (cfg p c 1 i) (x i) :=
    (min_le_right _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left e.small (θp (x i)).le) le_rfl)
  have h₄ := hn.absolute
  have h₅ := hp.upper
  have h₆ : E i ≤ cap := hp.small.trans ((sq_le e.wp.le (e.small.trans
    (by norm_num [cap]))).trans e.small)
  have hh := h.fine (X := v (x i)) (v := Line.d (p i) (c i)*v (x i)) (w := scale p c i^2*v (x i)^2)
    hn.dpos hp.dpos ha he
  have h₇ : offset (cfg p c 1 i) (x i) = |Line.d (p i) (c i)*v (x i)|+scale p c i^2*v (x i)^2 := by
    simp only [offset,cfg,coeff,hj,one_mul,abs_of_nonneg
      (mul_nonneg (sq_nonneg (scale p c i)) (sq_nonneg (v (x i))))]
  rw [h₇,hx'] at h₃
  rw [h₇] at h₅
  have hd := hh h₅ h₆ (vp _).le hω (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hz.1.le h₃ hu'.1 hu'.2
  apply shifted_drift (sq_nonneg _) _ ((hp.start).trans
    (by have := e.small; unfold cap at this; linarith only [this]))
  rw [hx'] at h₁
  simp only [Lane.P,bias,offset,cfg,coeff,hj,one_mul,neg_mul,abs_neg,hx',
    abs_of_nonneg (mul_nonneg (sq_nonneg (scale p c i)) (sq_nonneg (v (x i)))),
    abs_of_nonneg (mul_nonneg (sq_nonneg (scale p c i)) (sq_nonneg (v (left p c Γ M i))))]
    at h₂ h₄
  have h₄' := h₄
  rw [← sub_eq_add_neg] at h₄'
  apply large_drift (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) e.small h₁ (vp _).le h₄' (by simpa only [neg_mul] using h₂) hd
  intro ht
  exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_left ht (vp _)) (vp _).le

end Complete

end DH5.Line.Regular
end
