module

public import Solution.LaneLong

/-! ### An exponentially strong bound on the negative forcing and on the arriving height -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

namespace Flight
variable {q : Data} {u T t : ℝ} {r w : ℝ → ℝ} (e : Flight q u T r w)
include e

theorem initial_bound :
    ρ (r 0)*w 0 ≤ Real.exp (r 0)^2 := by
  have hh := e.strip _ (left_mem_Icc.mpr e.duration.le)
  apply (mul_le_of_le_one_right (ρp _).le hh.unit).trans
  have hv : m (r 0) ≤ Real.exp (r 0) := by
    apply le_of_mul_le_mul_left _ (vp (r 0))
    rw [ev,← small_m]
    exact sub_le_self _ (mp _).le
  rw [ρ,sq]
  exact mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le

theorem normalized_free (t : ℝ) :
    free r w t / u^2 ≤ Real.exp (2*length u r-t) := by
  have hu := e.basic.pos
  rw [free,length,show 2*(r 0-Real.log u)-t = 2*r 0+-t-2*Real.log u by ring,
    Real.exp_sub,Real.exp_add,two_mul,two_mul,Real.exp_add,Real.exp_add,Real.exp_log hu,← sq,← sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right e.initial_bound
    (Real.exp_pos _).le) (sq_nonneg _)

theorem finish_height {K : ℝ} (hT : Real.exp (r T) = K*u) (hk : 0 < K) :
    ρ (r T)*w T/u^2 ≤ Real.exp (2*length u r-T) + 2*|q.h|/u^3/K := by
  have he := e.feed (right_mem_Icc.mpr e.duration.le)
  have hp := e.basic.pos
  have hv := mul_le_mul (le_abs_self q.h) he.2.1 he.1 (abs_nonneg _)
  rw [e.height_eq (right_mem_Icc.mpr e.duration.le),add_div]
  apply add_le_add (e.normalized_free _)
  apply (div_le_div_of_nonneg_right hv (sq_nonneg u)).trans
  rw [v,Real.exp_neg,hT]
  field_simp
  exact le_rfl

theorem forcing {K : ℝ} (hT : Real.exp (r T) = K*u) (hk : 0 < K) (ht : 1 ≤ T) :
    -q.h/u^3 ≤ 4*K*Real.exp (2*length u r-T) := by
  have hp := e.basic.pos
  have he := e.feed (right_mem_Icc.mpr e.duration.le)
  have hs := he.2.2 rfl ht
  have hh := mul_pos (ρp (r T)) (e.strip _ (right_mem_Icc.mpr e.duration.le)).pos
  rw [e.height_eq (right_mem_Icc.mpr e.duration.le)] at hh
  rcases le_total 0 q.h with h|h
  · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h)
      (pow_pos hp _).le).trans (by positivity)
  have hb : -q.h*(v (r T)/4) ≤ free r w T := by
    linarith only [hh,mul_le_mul_of_nonneg_left hs (neg_nonneg.mpr h)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (e.normalized_free T)
    (show 0 ≤ 4*K by positivity))
  rw [v,Real.exp_neg,hT] at hb
  field_simp at hb ⊢
  linarith only [hb]

end Flight

namespace Long
variable {l : Filter ℕ} {q : ℕ → Data} {u T : ℕ → ℝ} {r w : ℕ → ℝ → ℝ}
    {K : ℝ} (e : Long l q u T r w K)
include e

theorem small_negative :
    ∀ᶠ i in l, -(q i).h/u i^3 ≤ Real.exp (-(T i/2)) := by
  filter_upwards [e.flight,e.finish,e.time.eventually (eventually_ge_atTop 1),
    (e.decay (by norm_num : (0:ℝ) < 1/2) 2).eventually_lt_const
      (inv_pos.mpr (mul_pos (by norm_num : (0:ℝ)<4) e.scale))] with i hi hj ht hh
  apply (hi.forcing hj e.scale ht).trans
  rw [← div_le_one (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
  rw [show 2*length (u i) (r i)-T i- -(T i/2) = 2*length (u i) (r i)-1/2*T i by ring]
  exact (mul_le_mul_of_nonneg_left hh.le (mul_pos (by norm_num) e.scale).le).trans_eq
    (mul_inv_cancel₀ (mul_pos (by norm_num) e.scale).ne')

theorem sign_limit {H : ℝ} (hh : Tendsto (fun i => (q i).h/u i^3) l (𝓝 H))
    [l.NeBot] : 0 ≤ H := by
  have ht := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (e.time.atTop_div_const (by norm_num : (0:ℝ)<2)))
  have hn := le_of_tendsto_of_tendsto hh.neg ht
    (e.small_negative.mono fun i hi => by rw [neg_div] at hi; exact hi)
  exact neg_nonpos.mp hn

theorem flat {ε : ℕ → ℝ} (ht : Tendsto (fun i => ε i*T i) l atTop)
    (he : ∀ᶠ i in l, 0 < ε i) (hn : ∀ᶠ i in l, (q i).h < 0) :
    Tendsto (fun i => ε i * Real.log (|(q i).h|/u i^3)) l atBot := by
  apply tendsto_atBot.2
  intro a
  filter_upwards [e.flight,he,hn,e.small_negative,ht.eventually (eventually_ge_atTop (-2*a))]
    with i hi hp hh hd hv
  rw [abs_of_neg hh]
  have hm := Real.log_le_log (div_pos (neg_pos.mpr hh) (pow_pos hi.basic.pos _)) hd
  rw [Real.log_exp] at hm
  linarith only [hv,mul_le_mul_of_nonneg_left hm hp.le]

end Long

end DH5.Line.Lane
end
