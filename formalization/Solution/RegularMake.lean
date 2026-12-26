module

public import Solution.RegularOde
public import Solution.VerticalEnd

/-! ### Aligning the left and right launches at the same angular cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}

theorem log_gap (e : Along p Γ c) (hm : 4 ≤ M) :
    Tendsto (fun i => left p c Γ M i-loc p c Γ 1 M i) atTop atTop := by
  obtain ⟨δ,hδ,hh⟩ := e.right_pos hm
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [hh,(e.enormous hm).eventually (eventually_gt_atTop 0),
    (e.separation hm).eventually_lt_const (Real.exp_pos (-a))] with i hi hj hk
  have h₁ : 0 < width p c Γ 1 M i := hδ.trans_le hi
  have hd := Real.log_lt_log (div_pos h₁ hj) hk
  rw [Real.log_div h₁.ne' hj.ne',Real.log_exp] at hd
  change a ≤ Real.log (width p c Γ (-1) M i)-Real.log (width p c Γ 1 M i)
  linarith only [hd]

theorem make (s : Core.Series l p c Γ 0 1 0 z k) (hh : High p Γ)
    (hw : ∀ᶠ i in l, ¬ Good (p i) (c i) (Γ i))
    (hm : 1000000 ≤ M) (hk : 1000000 ≤ K) (hb : 1 ≤ B)
    (hr : Trip l p c Γ 1 K M⁻¹ j x t g)
    (ht : ∀ᶠ i in l, Roof (p i) (c i) (Γ i) M (gate (p i) (c i) 1 (j i)) (x i) (u i))
    (hx : ∀ᶠ i in l, x i ≤ loc p c Γ 1 M i)
    (hu : ∀ᶠ i in l, 0 < vel u x i ∧ vel u x i ≤ 2 ∧
      (loc p c Γ 1 M i-x i)*(-3)-B ≤ Real.log (vel u x i) ∧ |curv u x i| ≤ B) :
    ∃ d f, Pair l p c Γ z k K M B j x d t f g u := by
  obtain ⟨d,f,hl⟩ := left_trip s.seq s.le hm hk
  have h₀ := (log_gap s.seq (by linarith only [hm] : 4 ≤ M)).mono_left s.le
  refine ⟨d,f,s,hh,hw,hm,hb,hl,hr,ht,?_,tendsto_atTop_mono' _ ?_ h₀⟩
  · filter_upwards [hu,hl.slide,hr.slide,h₀.eventually (eventually_ge_atTop 0),
      hr.long.distance.eventually (eventually_ge_atTop 0)] with i hi h₁ h₂ h₃ h₄
    refine ⟨hi.1,hi.2.1,?_,hi.2.2.2⟩
    change 0 ≤ (t i).r 0-Real.log (scale p c i) at h₄
    rw [h₂.first] at h₄
    rw [dist,length,h₁.first]
    change 0 ≤ left p c Γ M i-loc p c Γ 1 M i at h₃
    unfold left inward at h₃
    linarith only [hi.2.2.1,h₃,h₄]
  exact hx.mono fun _ hi => sub_le_sub_left hi _

end DH5.Line.Regular
end
