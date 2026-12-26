module

public import Solution.TailPolynomial

/-! ### Sign of the weighted integrand in the two tails -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

variable {p : Params} {C : Orbit} {s u α w : ℝ}

theorem scaled_lower (h : Regular p C) (hu : Hit C s u) (hs : u/s < 0) :
    u/s ≤ 12*|s|⁻¹ - rad C 0 (0,-1) := by
  rcases div_neg_iff.mp hs with ⟨hu',hs'⟩|⟨hu',hs'⟩
  · rw [abs_of_neg hs',inv_neg,div_le_iff_of_neg hs']
    rw [sub_mul,mul_neg,neg_mul,mul_assoc,inv_mul_cancel₀ hs'.ne,mul_one]
    linarith only [(h.lower hu).1 hu']
  rw [abs_of_pos hs',div_le_iff₀ hs']
  field_simp
  linarith only [(h.lower hu).2 hu']

theorem scaled_cubic (h : Regular p C) (hs : 12 ≤ |s|) : |G p s / M p s / s| ≤ 3 := by
  rw [abs_div,div_le_iff₀ (by linarith only [hs] : 0 < |s|)]
  linarith only [h.cubic s,hs]

theorem score_sign (h : Regular p C) (hu : Hit C s u) (hs : 12 ≤ |s|)
    (hw : 0 < w) (ha : 0 < 1+α-w)
    (ht : Z p α s/s + w*3 < 0)
    (hb : 0 < Z p α s/s - (1+α-w)*(12*|s|⁻¹-rad C 0 (0,-1)) - w*3) :
    score p α w s u ≤ 0 := by
  have hs' := abs_pos.mp (show 0 < |s| by linarith only [hs])
  have hm := M_pos p s
  have hd := hu.sign h.orbit
  have hd' := left_ne_zero_of_mul hd.ne'
  have he : value p α s u + w / M p s =
      (Z p α s/s - (1+α-w)*(u/s) + w*(G p s / M p s / s))/(den p s u/s) := by
    unfold value
    field_simp
    unfold den
    ring
  unfold score
  rw [he]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  have hsign : 0 < den p s u/s * (u/s) := by
    rw [← mul_div_mul_comm]
    exact div_pos hd (mul_self_pos.mpr hs')
  have hc := abs_le.mp (scaled_cubic h hs)
  rcases lt_or_gt_of_ne (right_ne_zero_of_mul hsign.ne') with hn|hp
  · apply div_nonpos_of_nonneg_of_nonpos _ (neg_of_mul_pos_left hsign hn.le).le
    linarith only [hb,mul_le_mul_of_nonneg_left (scaled_lower h hu hn) ha.le,
      mul_le_mul_of_nonneg_left hc.1 hw.le]
  apply div_nonpos_of_nonpos_of_nonneg _ (pos_of_mul_pos_left hsign hp.le).le
  linarith only [ht,mul_nonneg ha.le hp.le,mul_le_mul_of_nonneg_left hc.2 hw.le]

theorem unbounded_slopes {ι : Type*} {l : Ultrafilter ι} {p : ι → Params} {C : ι → Orbit}
    {q a : ℝ} {c d : ι → ℝ} {x y : ℝ} {α s u : ι → ℝ} {b : ℝ}
    (h : Family l p C q a c d x y)
    (hw : 0 < w) (hw₁ : 4*w < 1) (hw₂ : 3*w < b)
    (hα : Tendsto α l (𝓝 b)) (hs : Tendsto (fun i => |s i|) l atTop)
    (hu : ∀ᶠ i in l, Hit (C i) (s i) (u i)) :
    ¬ Tendsto (fun i => score (p i) (α i) w (s i) (u i)) l atTop := by
  have hz := lim_scaled_Z h.toCoeff hα hs
  have ha := (hα.const_add 1).sub_const w
  have ht := hz.add_const (w*3)
  have hb := (hz.sub (ha.mul (((tendsto_inv_atTop_zero.comp hs).const_mul 12).sub h.down))).sub_const
    (w*3)
  intro hn
  obtain ⟨i,hi,hj,hk,hl,hm,hp,hx⟩ := (h.reg.and (hu.and
    ((hs.eventually (eventually_ge_atTop 12)).and
    ((ha.eventually_const_lt (by linarith only [hw₂,hw] : 0 < 1+b-w)).and
    ((ht.eventually_lt_const (by linarith only [hw₂] : -b+w*3 < 0)).and
    ((hb.eventually_const_lt (by linarith only [hw₁] : 0 < -b-(1+b-w)*(12*0-1)-w*3)).and
    (hn.eventually (eventually_gt_atTop 0)))))))).exists
  exact hx.not_ge (score_sign hi hj hk hw hl hm hp)

end DH5.Chart
end
