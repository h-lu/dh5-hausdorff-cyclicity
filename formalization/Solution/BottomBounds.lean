module

public import Solution.BottomRate

/-! ### Bounds relative to the actual angular speed, including arbitrarily slow arcs -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom

def size (p : Params) := |p.δ|+|p.a₂|+|p.a₁|+|p.a₀|

theorem size_nonneg (p : Params) : 0 ≤ size p := by unfold size; positivity

theorem size_zero {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    Tendsto (fun i => size (p i)) atTop (𝓝 0) := by
  obtain ⟨ha,hb,hd⟩ := h.limit (Or.inl rfl)
  simpa [size] using! ((hd.abs.add hb.abs).add h.coeff.abs).add ha.abs

variable {p : Params} {C : Orbit} {t : ℝ}

theorem g_le (p : Params) (ht : |t| ≤ 1) : |g p t| ≤ size p := by
  have hp (c : ℝ) (n : ℕ) : |c*t^n| ≤ |c| := by
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  refine (abs_sub _ _).trans (add_le_add ?_ (hp _ 3))
  refine (abs_add_le _ _).trans (add_le_add ?_ (hp _ 2))
  exact (abs_sub _ _).trans (add_le_add le_rfl (by simpa using hp p.a₂ 1))

theorem dg_le (p : Params) (ht : |t| ≤ 1) : |dg p t| ≤ 3*size p := by
  have h₂ : |2*p.a₁*t| ≤ 2*|p.a₁| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by positivity) ht
  have h₃ : |3*p.a₀*t^2| ≤ 3*|p.a₀| := by
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
  unfold dg size
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) h₃).trans ?_)
  rw [abs_neg]
  linarith only [h₂,abs_nonneg p.a₁,abs_nonneg p.a₂,abs_nonneg p.δ]

structure Small (p : Params) (C : Orbit) : Prop extends Strip p C where
  eps_le : p.ε ≤ 1/2
  size_le : size p ≤ a^2/4

theorem small {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    ∀ᶠ i in atTop, Small (p i) (C i) := by
  filter_upwards [strip h,h.norm.2.1.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    (size_zero h).eventually_lt_const (by norm_num [a] : (0:ℝ) < a^2/4)] with i hi hj hk
  exact ⟨hi,hj.le,hk.le⟩

namespace Small

theorem speed_start (h : Small p C) : a^2/2 ≤ speed p (-a) (W C (-a)) := by
  have ht : -a ∈ Icc (-a) a := left_mem_Icc.mpr (neg_le_self a_pos.le)
  have hw := (h.bounds _ ht).1.1
  have hg := (abs_le.mp (g_le p (t := -a) (by norm_num [a]))).2.trans h.size_le
  have hl : g p (-a)/W C (-a) ≤ a^2/2 := by
    rw [div_le_iff₀ (pos h.orbit.2 _)]
    norm_num [a] at hg hw ⊢
    linarith only [hg,hw]
  rw [speed,neg_sq]
  linarith only [hl,sq_nonneg p.ε]

theorem speeds (h : Small p C) (ht : t ∈ Icc (-a) a) :
    speed p t (W C t) ≤ 1 ∧
    0 < g p t/(W C t)^2 ∧ g p t/(W C t)^2 ≤ 4*size p ∧
    0 < g p t/(W C t)^3 ∧ g p t/(W C t)^3 ≤ 8*size p ∧
    |dg p t/W C t| ≤ 6*size p := by
  have ht₁ : |t| ≤ 1 := (abs_le.mpr ht).trans (by norm_num [a])
  have hw := pos h.orbit.2 t
  have hw' : 1/2 ≤ W C t := by linarith only [(h.bounds t ht).1.1]
  have hg := h.g_pos ht
  have hl := (le_abs_self _).trans (g_le p ht₁)
  have ha := size_nonneg p
  refine ⟨?_,by positivity,?_,by positivity,?_,?_⟩
  · have hb := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
    rw [sq_abs] at hb
    unfold speed
    norm_num [a] at hb
    linarith only [hb,pow_le_pow_left₀ h.eps.le h.eps_le 2,(div_pos hg hw)]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hw' 2) ha]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hw' 3) ha]
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
  linarith only [dg_le p ht₁,mul_le_mul_of_nonneg_left hw' ha]

theorem relative (h : Small p C) (ht : t ∈ Icc (-a) a) :
    |drift p t (W C t)| ≤ 1/4 ∧
    FW p t (W C t)*speed p t (W C t) ∈ Icc (-2:ℝ) (-3/4) := by
  obtain ⟨_,hg,hl,_,_,hd⟩ := h.speeds ht
  have hf := (h.bounds _ ht).2
  have hb := mul_le_mul hl hf.2.le hf.1.le (mul_nonneg (by norm_num) (size_nonneg p))
  have hp := mul_pos hg hf.1
  rw [drift,FW,div_mul_cancel₀ _ (speed_pos h.orbit t).ne',abs_le]
  have hs := h.size_le
  norm_num [a] at hs ht
  constructor <;> constructor <;> linarith only [ht.1,ht.2,hs,hb,hp,(abs_le.mp hd).1,
    (abs_le.mp hd).2]

end Small
end DH5.Bottom
end
