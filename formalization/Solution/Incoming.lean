module

public import Solution.LeftStrip

/-! ### Incoming height smaller than every power of the horizontal scale -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Infinity
open Chart

variable {p : Params} {C : Orbit} {η t : ℝ}

theorem small_cubic (hp : p.ε ≤ 1) (hp' : 0 < p.ε) (hd : 0 ≤ p.δ)
    (hη : 0 < η) (hη' : η ≤ 1) (hc : |p.a₂| ≤ η/4) (hδ : p.δ ≤ η/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : μ p ≤ η/4*t) :
    M p (-t) ≤ 2 ∧ |G p (-t)| ≤ η*t^2 := by
  have he := pow_le_pow_left₀ hp'.le hp 2
  have hs := pow_le_pow_left₀ ht ht' 2
  rw [M,even_two.neg_pow]
  refine ⟨by linarith only [mul_le_mul he hs (sq_nonneg t) (sq_nonneg 1)],?_⟩
  have hm' := hm.trans (show η/4*t ≤ t from by
    exact mul_le_of_le_one_left ht (by linarith only [hη']))
  have h₁ := (a₀ p).trans (show μ p^2 ≤ η/4*t*t from by
    rw [sq]; exact mul_le_mul hm hm' (nonneg p) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_right ((a₁ p).trans hm) ht
  have h₃ := mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd ht' |>.trans hδ) (sq_nonneg t)
  unfold G
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  apply le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _)
  simp only [abs_mul,abs_pow,abs_neg,abs_of_nonneg ht,abs_of_nonneg hd]
  linarith only [h₁,h₂,h₃,h₄]

theorem height_power (h : marked (normalField p) 0 C) (hd : 0 ≤ p.δ)
    (ht : 0 < t) (hb : t ≤ 1) (N : ℕ) (hN : 3*η*N ≤ 1)
    (hg : ∀ s ∈ Icc t 1, M p (-s)*V C (-s)-G p (-s) ≤ 3*η*s^2) :
    V C (-t) ≤ V C (-1)*t^N := by
  apply sub_nonpos.mp
  apply nonpos_at_left (f := fun s => V C (-s)-V C (-1)*s^N) hb
    (by have := (lower h).continuous; fun_prop) (by simp)
  intro s hs h'
  have hs₀ := ht.trans_le hs.1
  have h₁ := sub_pos.mp h'
  have h₂ := pos_V h.2 (-s)
  have h₃ := slow h hs₀.le hd
  have h₄ := backward_pos h (-s)
  have h₅ := hg s ⟨hs.1,hs.2.le⟩
  have hv := pos_V h.2 (-1)
  refine ⟨_,(backward_deriv h s).sub (((hasDerivAt_id' s).fun_pow N).const_mul _),?_⟩
  simp only [mul_one]
  rw [sub_pos]
  have hr : (N:ℝ)*s^(N-1)*s = (N:ℝ)*s^N := by
    cases N with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one,mul_assoc,← pow_succ]
  apply lt_of_mul_lt_mul_right _ h₄.le
  refine lt_of_le_of_lt ?_ h₃
  refine (mul_le_mul_of_nonneg_left h₅ (by positivity :
    0 ≤ V C (-1) * (↑N * s ^ (N-1)))).trans ?_
  calc
    _ = (3*η*N)*(s*(V C (-1)*s^N)) := by
      linear_combination 3*η*s*V C (-1)*hr
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) hN).trans
      (mul_le_mul_of_nonneg_left h₁.le hs₀.le)

structure Incoming (p : Params) (C : Orbit) (η : ℝ) : Prop where
  orbit : marked (normalField p) 0 C
  eps : 0 < p.ε
  eps_le : p.ε ≤ 1
  delta : 0 < p.δ
  delta_le : p.δ ≤ η/4
  quad : |p.a₂| ≤ η/4
  end_lt : V C (-1) < η
  pos : 0 < η
  small : η ≤ 1/8

theorem incoming {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0)
    (he : 0 < η) (hs : η ≤ 1/8) : ∀ᶠ i in atTop, Incoming (p i) (C i) η := by
  obtain ⟨_,hc,hδ⟩ := h.limit (Or.inl rfl)
  have hv := negative_limit h (s := fun _ => -1) tendsto_const_nhds (by norm_num)
  have hk : 0 < η/4 := by positivity
  rw [← abs_zero (α := ℝ)] at hk
  filter_upwards [h.norm.2.1.eventually_lt_const one_pos,h.roots.1,
    hδ.abs.eventually_lt_const hk,hc.abs.eventually_lt_const hk,hv.eventually_lt_const he]
    with i hi hj hd ha hb
  exact ⟨h.orbit i,h.norm.1 i,hi.le,hj.1,(le_abs_self _).trans hd.le,ha.le,hb,he,hs⟩

namespace Incoming
variable (h : Incoming p C η)
include h

theorem cubic (ht : t ∈ Icc (0:ℝ) 1) (hm : μ p ≤ η/4*t) :
    M p (-t) ≤ 2 ∧ |G p (-t)| ≤ η*t^2 :=
  small_cubic h.eps_le h.eps h.delta.le h.pos (by linarith [h.small]) h.quad h.delta_le ht.1 ht.2 hm

theorem height (ht : t ∈ Icc (0:ℝ) 1) (hm : μ p ≤ η/4*t) : V C (-t) < η*t^2 := by
  refine strip h.orbit h.delta.le ht.1 ht.2 h.small (by simpa using h.end_lt) ?_
  intro s hs
  have hb := h.cubic ⟨ht.1.trans hs.1,hs.2⟩
    (hm.trans (mul_le_mul_of_nonneg_left hs.1 (div_nonneg h.pos.le (by norm_num))))
  exact ⟨hb.1,(neg_le_abs _).trans hb.2⟩

theorem mu_pos : 0 < μ p := by
  by_contra! hn
  have h₁ := h.height (t := 0) ⟨le_rfl,one_pos.le⟩ (by simpa using hn)
  simp only [neg_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at h₁
  exact (pos_V h.orbit.2 _).not_gt h₁

theorem power (ht : t ∈ Icc (0:ℝ) 1) (hm : μ p ≤ η/4*t)
    {N : ℕ} (hN : 3*η*N ≤ 1) : V C (-t) ≤ V C (-1)*t^N := by
  have ht₀ := pos_of_mul_pos_right (h.mu_pos.trans_le hm) (div_nonneg h.pos.le (by norm_num))
  refine height_power h.orbit h.delta.le ht₀ ht.2 N hN ?_
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨ht.1.trans hs.1,hs.2⟩
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hs.1 (div_nonneg h.pos.le (by norm_num)))
  have hb := h.cubic hs' hm'
  have hv := h.height hs' hm'
  linarith only [mul_le_mul_of_nonneg_right hb.1 (pos_V h.orbit.2 (-s)).le,hv,(abs_le.mp hb.2).1]

end Incoming
end DH5.Infinity
end
