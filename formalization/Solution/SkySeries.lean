module

public import Solution.SkyLimits

/-! ### Exponential expansion for every normalized sequence with limiting coefficient one -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Sky

variable {p : ℕ → Params} {c : ℕ → ℝ} {Γ : ℕ → Orbit} (e : Along p Γ c)
include e

theorem Along.zones {M : ℝ} (hm : 4 ≤ M) :
    ∃ δ > 0, ∀ᶠ i in atTop, Zone (p i) (c i) (Γ i) M δ := by
  obtain ⟨K,hK,hb⟩ := e.radius (-M)
  let δ := min (1/256) (K⁻¹/256)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [e.simple,hb,e.center.eventually_const_lt (by norm_num : (-5:ℝ)/4 < -1),
    e.center.eventually_lt_const (by norm_num : (-1:ℝ)< -3/4),
    e.k.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    e.k.eventually_lt_const (by norm_num : (1:ℝ)<2),
    e.lim.height.abs.eventually_lt_const (by norm_num : |(0:ℝ)| < 1/4),
    e.proximity M (δ^4/4) (by positivity)] with i hi hi' h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨hi,e.seq.orbit i,hm,hd,min_le_left _ _,⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩,
    h₅.le,fun s hs => (h₆ s hs).1,?_⟩
  rw [radius_eq hi (e.seq.orbit _)]
  exact le_trans (by rw [one_div]; linarith only [show δ ≤ K⁻¹/256 from min_le_right _ _])
    (one_div_le_one_div_of_le (radius_pos hi (e.seq.orbit _) _) hi' |>.trans_eq (one_div _))

theorem Along.diff : ∃ K > 0, ∀ᶠ i in atTop,
    Sky.diff (p i) (c i) ≤ K*(p i).ε^2 := by
  obtain ⟨K,hK,hb⟩ := e.seq.norm.2.2
  have hq := e.seq.lim_gp (Or.inr rfl) e.lim.root
  refine ⟨32*K,by positivity,?_⟩
  filter_upwards [e.simple,hb,hq.eventually_lt_const (by norm_num : (1:ℝ)<2),
    e.lim.base.abs.eventually_lt_const (by norm_num : |(1:ℝ)|<2)] with i hi ht hh hu
  have hd := hi.2.2.2.1
  rw [G_second,Chart.deriv_G] at hd
  rw [Sky.diff,Sky.k,gap hi.2.2.2.2.ne']
  have hδ : 0 < (p i).δ := pos_of_mul_pos_right
    ((sq_nonneg _).trans_lt (sub_pos.mp hd)) (mul_pos (by norm_num) hi.2.1).le
  have hv := mul_le_mul_of_nonneg_right hh.le hδ.le
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hu.le 2
  rw [sq_abs] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ hd.le,hv,
    (le_abs_self _).trans ht.2.2.2,sq_nonneg ((p i).a₂+3*(p i).δ*c i)]

theorem Along.expansion {M : ℝ} (hm : 4 ≤ M) :
    ∃ d > 0, ∀ᶠ i in atTop, d ≤ (p i).ε *
      (graph (p i) (c i) (Γ i) M-graph (p i) (c i) (Γ i) (-M)) := by
  obtain ⟨δ,hd,hz⟩ := e.zones hm
  obtain ⟨K,hK,hb⟩ := e.diff
  have ht := e.seq.norm.2.1.mul_const (128*M^2)
  rw [zero_mul] at ht
  have hu : 0 < 16*δ/(K+2)/2 := by positivity
  refine ⟨_,hu,?_⟩
  filter_upwards [hz,hb,ht.eventually_lt_const hu,e.seq.norm.2.1.eventually_lt_const
    (by norm_num : (0:ℝ)<1/4)] with i hi hi' hj hk
  linarith only [hi.gain (e.seq.norm.1 _) hk.le hK hi',hj]

end DH5.Line
end
