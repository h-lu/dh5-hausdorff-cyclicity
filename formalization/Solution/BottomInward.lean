module

public import Solution.BottomRegion
public import Solution.ScalarBounds

/-! ### Inward inequalities for the two moving boundaries -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom

variable {p : Params} {t w : ℝ}

theorem Box.rate (h : Box p t w) (hp : Gate p) (ht : t ∈ Icc (-a) a) :
    F p t w ∈ Icc (0:ℝ) 2 := by
  have hs := h.speed hp ht
  exact ⟨div_nonneg h.2.1 hs.le,(div_le_iff₀ hs).mpr h.2.2⟩

theorem Box.speeds (h : Box p t w) (hp : Gate p) (ht : t ∈ Icc (-a) a) :
    0 < g p t/w^2 ∧ g p t/w^2 ≤ 4*size p ∧
    0 < g p t/w^3 ∧ g p t/w^3 ≤ 8*size p ∧ |dg p t/w| ≤ 6*size p := by
  have ht₁ : |t| ≤ 1 := (abs_le.mpr ht).trans (by norm_num [a])
  have hw := h.pos
  have hg := hp.gpos t ht
  have hl := (le_abs_self _).trans (g_le p ht₁)
  have ha := size_nonneg p
  refine ⟨by positivity,?_,by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h.1.1 2) ha]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h.1.1 3) ha]
  rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
  linarith only [dg_le p ht₁,mul_le_mul_of_nonneg_left h.1.1 ha]

theorem Box.relative (h : Box p t w) (hp : Gate p) (ht : t ∈ Icc (-a) a) :
    |drift p t w| ≤ 1/4 ∧ FW p t w*Bottom.speed p t w ∈ Icc (-2:ℝ) (-3/4) := by
  obtain ⟨hg,hl,_,_,hd⟩ := h.speeds hp ht
  have hf := h.rate hp ht
  have hb := mul_le_mul hl hf.2 hf.1 (mul_nonneg (by norm_num) (size_nonneg p))
  have hn := mul_nonneg hg.le hf.1
  rw [drift,FW,div_mul_cancel₀ _ (h.speed hp ht).ne',abs_le]
  have hs := hp.bound
  norm_num [a] at hs ht
  constructor <;> constructor <;> linarith only [ht.1,ht.2,hs,hb,hn,(abs_le.mp hd).1,
    (abs_le.mp hd).2]

def df (p : Params) (t w : ℝ) := w - p.a₁ + 2*p.a₀*t - (1-t)*F p t w

theorem df_deriv {u : ℝ → ℝ} (h : HasDerivAt u (F p t (u t)) t) :
    HasDerivAt (fun r => f p r (u r)) (df p t (u t)) t := by
  have hi := hasDerivAt_id' t
  convert! ((((((hi.const_sub 1).neg.mul h).add_const 1).add_const p.a₂).sub
    (hi.const_mul p.a₁)).add ((hi.fun_pow 2).const_mul p.a₀)) using 1
  simp only [df,Pi.neg_apply]
  ring

theorem inward (h : Box p t w) (hp : Gate p) (ht : t ∈ Icc (-a) a) :
    (f p t w = 0 → 0 < df p t w) ∧
    (f p t w = 2 * speed p t w → df p t w < 2 * drift p t w) := by
  have hb := h.strict hp ht
  have hd := (abs_le.mp (h.relative hp ht).1).1
  have h₀ := mul_le_of_le_one_right (abs_nonneg p.a₀)
    ((abs_le.mpr ht).trans (by norm_num [a] : a ≤ 1))
  rw [← abs_mul] at h₀
  have hs := hp.bound
  norm_num [a,size] at hs ht
  constructor
  · intro he
    rw [df,F,he,zero_div]
    linarith only [hb.1,hs,abs_nonneg p.δ,abs_nonneg p.a₂,h₀,neg_le_abs (p.a₀*t),
      le_abs_self p.a₁,abs_nonneg p.a₁]
  intro he
  rw [df,F,he,mul_div_cancel_right₀ _ (h.speed hp ht).ne']
  linarith only [hb.2,hd,ht.2,hs,abs_nonneg p.δ,abs_nonneg p.a₂,h₀,le_abs_self (p.a₀*t),
    neg_le_abs p.a₁,abs_nonneg p.a₁]

theorem nonneg_right {u : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt u d t) (h : 0 ≤ u t)
    (h' : u t = 0 → 0 < d) : ∀ᶠ s in 𝓝[>] t, 0 ≤ u s := by
  rcases h.eq_or_lt with he | he
  · exact (after_pos hd (h' he.symm)).mono fun _ hv => h.trans hv.le
  exact ((hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt he).mono
    fun _ hv => hv.le

theorem step (hp : Gate p) (t) (ht : t ∈ Ico (-a) a) (u : ℝ → ℝ)
    (hm : (t,u t) ∈ region p) (hd : HasDerivAt u (F p t (u t)) t) :
    ∀ᶠ s in 𝓝[>] t, (s,u s) ∈ region p := by
  have h : Box p t (u t) := hm.2
  obtain ⟨hl,hr⟩ := inward h hp hm.1
  obtain ⟨hw,hy⟩ := h.strict hp hm.1
  have hb : Icc (1/2:ℝ) (3/2) ∈ 𝓝 (u t) := Icc_mem_nhds (by linarith) (by linarith)
  have hf := df_deriv hd
  have hs := (drift_deriv h.pos hd).const_mul 2
  filter_upwards [Ioo_mem_nhdsGT ht.2,mem_nhdsWithin_of_mem_nhds (hd.continuousAt hb),
    nonneg_right hf h.2.1 hl,nonneg_right (hs.sub hf) (sub_nonneg.mpr h.2.2)
      (fun he => sub_pos.mpr (hr (sub_eq_zero.mp he).symm))] with s h₁ h₂ h₃ h₄
  exact ⟨⟨ht.1.trans h₁.1.le,h₁.2.le⟩,h₂,h₃,sub_nonneg.mp h₄⟩

end DH5.Bottom
end
