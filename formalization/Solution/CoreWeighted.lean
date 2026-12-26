module

public import Solution.CoreRegularLimit

/-! ### A strict loss in the logarithmic height gain for nonnegative forcing -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

namespace Series
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} (e : Series l p c Γ b a H z k)
include e

theorem weighted (x y : ℝ) :
    ∃ r ∈ Ico (0:ℝ) 1, ∃ K > 0, ∀ᶠ i in l, ∀ t ∈ Icc x y,
      (d (cfg p c i) (curve p c Γ i) t-r*t) / vel p c Γ i t ≤ K := by
  have hs : ∃ r ∈ Ico (0:ℝ) 1, ∀ t, a-b*t+z t = 0 → t-b-r*t < 0 := by
    by_cases h : Saddle b a H
    · let q := a/b
      have hq : 0 < q := div_pos h.2.1 h.1
      let δ := min (1/2) (b/(2*q))
      have hd : 0 < δ := lt_min (by norm_num) (div_pos h.1 (by positivity))
      have h₁ : δ ≤ 1/2 := min_le_left _ _
      have h₂ : δ ≤ b/(2*q) := min_le_right _ _
      refine ⟨1-δ,⟨by linarith only [h₁],by linarith only [hd]⟩,?_⟩
      intro t ht
      rw [show t = q from (e.shape.saddle_stop h ht).1]
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*q)).mp h₂,h.1]
    exact ⟨0,⟨le_rfl,one_pos⟩,fun t ht => by
      rw [zero_mul,sub_zero]
      exact lt_of_not_ge fun hh => h (e.shape.stop ht hh).1⟩
  obtain ⟨r,hr,hh⟩ := hs
  refine ⟨r,hr,?_⟩
  apply bounded
  intro u t _ hn ht
  have hd := (e.divg hn ht).sub (ht.const_mul r)
  rcases (e.drift t).eq_or_lt with hv|hv
  · intro hf
    obtain ⟨j,hj,hj',hj''⟩ := ((hd.eventually_lt_const (hh _ hv.symm)).and
      ((e.seq.control (hn.mono_right e.le) ht).and
        (hf.eventually (eventually_ge_atTop 0)))).exists
    exact (div_neg_of_neg_of_pos hj hj'.1.speed).not_ge hj''
  exact not_tendsto_atTop_of_tendsto_nhds (hd.div (e.speed hn ht) hv.ne')

theorem loss {x y : ℝ} (hxy : x < y) (hx : 0 < a-b*x+z x) (hy : 0 < a-b*y+z y) :
    ∃ r ∈ Ico (0:ℝ) 1, ∃ K, ∀ᶠ i in l, 0 ≤ h (p i) (c i) →
      Real.log (deriv (out (p i) (c i) x y) (curve p c Γ i x)) ≤
      K+r*(Real.log (curve p c Γ i y)-Real.log (curve p c Γ i x)) := by
  obtain ⟨r,hr,M,_,he⟩ := e.weighted x y
  refine ⟨r,hr,(y-x)*M+Real.log (a-b*x+z x)-Real.log (a-b*y+z y)+2,?_⟩
  filter_upwards [he,e.extent x y,(e.endpoint_flux hx).eventually_lt_const (lt_add_one _),
    (e.endpoint_flux hy).eventually_const_lt (sub_one_lt _),e.seq.scales.filter_mono e.le]
    with i hi ht hu hv hp
  intro hh
  obtain ⟨j,m,hj,hf,_⟩ := jets hxy ht
  have hH : 0 ≤ (cfg p c i).H := div_nonneg hh (pow_pos hp.pos 3).le
  have h₁ := Core.upper
    (f := fun t => fluxLog (cfg p c i) (curve p c Γ i) j t - r*Real.log (curve p c Γ i t))
    (K := M) hxy.le (fun t ha => by
      have hz := (ht t ha).pos
      have hw := (ht t ha).speed
      refine ⟨_,(hj.flux_d ha).sub (((hj.ode _ ha).log hz.ne').const_mul r),?_⟩
      apply le_trans _ (hi t ha)
      change _ - r*((t*curve p c Γ i t+(cfg p c i).H)/vel p c Γ i t/curve p c Γ i t) ≤ _
      change 0 < curve p c Γ i t at hz
      change 0 < vel p c Γ i t at hw
      change _ / vel p c Γ i t - _ ≤ _
      field_simp
      linarith only [mul_nonneg hr.1 hH])
  rw [fluxLog,fluxLog,hj.start,mul_one,
    Real.log_mul (ht _ (right_mem_Icc.mpr hxy.le)).speed.ne'
      (hj.pos _ (right_mem_Icc.mpr hxy.le)).ne',hf] at h₁
  change Real.log (vel p c Γ i y)+Real.log (deriv _ _) - _ -
    (Real.log (vel p c Γ i x) - _) ≤ _ at h₁
  linarith only [hu,hv,h₁]

end Series

end DH5.Line.Core
end
