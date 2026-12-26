module

public import Solution.LowerLine

/-! ### Supporting lines in the projected plane and transversality of the lower arc -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

theorem left_sign {f : ℝ → ℝ} {t a : ℝ} (hd : HasDerivAt f a t) (ht : 0 < t)
    (hh : ∀ s ∈ Ico 0 t, f s ≤ f t) : 0 ≤ a := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (neg_lt_zero.mpr ht)).filter_mono
      (nhdsWithin_le_nhds (s := Iio 0))] with s hs he
  have hn : s < 0 := hs
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hn.le)
    (sub_nonpos.mpr (hh _ ⟨by linarith only [he], by linarith only [hn]⟩))

variable {p : Params} {c : ℝ} {Γ : Orbit} {z q : Point}

theorem tangent_disk (hc : marked (normalField p) 0 Γ) (hz : z ∈ Γ)
    (hq : q ∈ disk Γ) :
    det2 ((normalField p).eval z) (q-z) ≥ 0 := by
  obtain ⟨n,hn⟩ := support_exists hc hz
  have hp := marked_rotation_zero hc (Chart.zero p) one_pos (Or.inl hz)
    (fun he => hc.2.1 (he ▸ hz))
  have ha := hn.level
  have hb := hn.below q hq
  rw [sub_zero] at ha hb
  have he : det2 ((normalField p).eval z) (q-z) =
      det2 z ((normalField p).eval z) * (form n z-form n q)
      + det2 z q * form n ((normalField p).eval z) +
      det2 ((normalField p).eval z) (q-z) * (1-form n z) := by
    dsimp [det2,form]
    ring
  rw [he,ha,hn.tangent]
  simpa using mul_nonneg hp.le (sub_nonneg.mpr hb)

theorem support (_gs : GSimple p c) (hc : marked (normalField p) 0 Γ) (hz : z ∈ Γ)
    (hq : q ∈ disk Γ) :
    dy p c z * (x p c q-x p c z) ≤ dx p c z * (y p c q-y p c z) := by
  apply sub_nonneg.mp
  have ha := det p c ((normalField p).eval z) (q-z)
  have hb := mul_nonneg (div_nonneg (sq_nonneg (D p c)) (Chart.M_pos p c).le)
    (tangent_disk hc hz hq)
  rw [← ha] at hb
  convert hb using 1
  dsimp [det2,dx,dy,linear,x,y,Z]
  ring

def Within (p : Params) (c : ℝ) (Γ : Orbit) (r : ℝ) : Prop :=
  (∃ z ∈ Γ, x p c z < r) ∧ ∃ q ∈ Γ, r < x p c q

theorem cross (gs : GSimple p c) (hc : marked (normalField p) 0 Γ) (hz : z ∈ Γ)
    (hr : Within p c Γ (x p c z)) (hn : 0 ≤ dx p c z) : 0 < dx p c z := by
  rcases hn.eq_or_lt with he|he
  · obtain ⟨⟨u,hu,h₁⟩,v,hv,h₂⟩ := hr
    have ha := support gs hc hz (Or.inl hu)
    have hb := support gs hc hz (Or.inl hv)
    rw [← he,zero_mul] at ha hb
    have hd := le_antisymm (nonpos_of_mul_nonpos_left hb (sub_pos.mpr h₂))
      (nonneg_of_mul_nonpos_left ha (sub_neg.mpr h₁))
    have hp := marked_rotation_zero hc (Chart.zero p) one_pos (Or.inl hz)
      (fun he => hc.2.1 (he ▸ hz))
    have ht := mul_pos (div_pos (sq_pos_of_pos gs.2.2.2.2) (Chart.M_pos p c)) hp
    rw [← det,det2,show (linear p c _).2 = _ from hd,
      show (linear p c _).1 = _ from he.symm] at ht
    simp at ht
  exact he

end DH5.Line
end
