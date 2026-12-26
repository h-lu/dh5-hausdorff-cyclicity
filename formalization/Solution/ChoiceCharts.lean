module

public import Solution.ChoiceRates

/-! ### Choice of the common section height after fixing the two rates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def both (r l j : ℝ) := if j = 1 then r else l

@[simp] theorem both_right (r l : ℝ) : both r l 1 = r := by simp [both]
@[simp] theorem both_left (r l : ℝ) : both r l (-1) = l := by norm_num [both]

namespace Law
variable {L : Law} {δ M j : ℝ}

theorem RampArea.resize (h : L.RampArea j δ M) (u : ℝ) :
    ({L with h := u} : Law).RampArea j δ M := by
  refine ⟨h.large,h.small,fun x hx => ?_,h.lip⟩
  obtain ⟨ha,hb,hc,hd,he⟩ := h.slope x hx
  exact ⟨ha,hb,hc,hd,he⟩

theorem RampArea.ends (h : L.RampArea j δ M) (hb : L.Basic) (hj : sense j)
    (hd : 8*L.h ≤ δ) (N : ℝ) :
    ∀ᶠ Z in atBot, L.RampBox ⟨Z,N⟩ j δ M := by
  have ht := Real.tendsto_exp_atBot
  have h₁ := ht.const_mul (2*M)
  have h₂ := Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul M)
  rw [mul_zero] at h₁
  rw [mul_zero,Real.exp_zero] at h₂
  filter_upwards [ht.eventually_lt_const h.small,h₁.eventually_lt_const
    (show 0 < L.h/4 by linarith only [hb.height]),
    h₂.eventually_lt_const (by norm_num : (1:ℝ)<2)] with z hz hi hj'
  exact ⟨h,hb,hj,hd,hz.le,hi.le,hj'.le⟩

end Law

theorem choose_charts {b τ : ℝ} (hb : b ∈ Ioo a (3/4)) (ht : τ ∈ Ioo (0:ℝ) 1) (N : ℝ) :
    ∃ h Z : ℝ, ∃ δ M : ℝ → ℝ, h ≤ 1/64 ∧ Real.exp Z ≤ 1/8 ∧
      ∀ j, sense j → (Law.mk b τ h).RampBox ⟨Z,N⟩ j (δ j) (M j) := by
  let L : Law := ⟨b,τ,0⟩
  have hg (j) : 0 < L.rate j := Law.rate_pos ht.1 ⟨hb.1,hb.2.trans (by norm_num)⟩ j
  obtain ⟨r,U,hu⟩ := Law.area (hg 1)
  obtain ⟨l,V,hv⟩ := Law.area (hg (-1))
  let h := min (1/64) (min (r/8) (l/8))
  have hp : 0 < h := lt_min (by norm_num)
    (lt_min (by linarith only [hu.small]) (by linarith only [hv.small]))
  have hh : h ≤ 1/64 := min_le_left ..
  have hr : 8*h ≤ r := by linarith only [show h ≤ r/8 from min_le_of_right_le (min_le_left _ _)]
  have hl : 8*h ≤ l := by linarith only [show h ≤ l/8 from min_le_of_right_le (min_le_right _ _)]
  have hn : (Law.mk b τ h).Basic :=
    ⟨hb.1,hb.2,ht.1,ht.2,hp,by change h < _; linarith⟩
  obtain ⟨Z,hZ,h₁,h₂⟩ := ((Real.tendsto_exp_atBot.eventually_lt_const (by norm_num :
    (0:ℝ) < 1/8)).and (((hu.resize h).ends hn (.inl rfl) hr N).and
      ((hv.resize h).ends hn (.inr rfl) hl N))).exists
  refine ⟨h,Z,both r l,both U V,hh,hZ.le,fun j hj => ?_⟩
  rcases hj with rfl|rfl
  · rw [both_right,both_right]; exact h₁
  rw [both_left,both_left]; exact h₂

end DH5.Three
end
