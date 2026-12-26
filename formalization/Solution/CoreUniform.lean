module

public import Solution.CoreSlope

/-! ### Uniform estimates on a fixed family of central sections -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

theorem section_limit {ι : Type} {l : Ultrafilter ι} {t : ι → ℝ} {x y : ℝ}
    (h : ∀ᶠ j in l, t j ∈ Icc x y) : ∃ r ∈ Icc x y, Tendsto t l (𝓝 r) := by
  obtain ⟨r,hr,he⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map t l)
    (by rw [Ultrafilter.coe_map,le_principal_iff,mem_map]; exact h)
  rw [Ultrafilter.coe_map] at he
  exact ⟨r,hr,he⟩

theorem uniform {l : Filter ℕ} {f : ℕ → ℝ → Prop} {x y : ℝ}
    (h : ∀ (u : Ultrafilter (ℕ × ℝ)) (r : ℝ), r ∈ Icc x y →
      Tendsto (@Prod.fst ℕ ℝ) u l → Tendsto (@Prod.snd ℕ ℝ) u (𝓝 r) →
      ∀ᶠ j : ℕ × ℝ in u, f j.1 j.2) :
    ∀ᶠ i in l, ∀ t ∈ Icc x y, f i t := by
  apply along_choices
  intro u hn ht
  obtain ⟨r,hr,he⟩ := section_limit (t := @Prod.snd ℕ ℝ) ht
  exact h u r hr hn he

theorem bounded {l : Filter ℕ} {f : ℕ → ℝ → ℝ} {x y : ℝ}
    (h : ∀ (u : Ultrafilter (ℕ × ℝ)) (r : ℝ), r ∈ Icc x y →
      Tendsto (@Prod.fst ℕ ℝ) u l → Tendsto (@Prod.snd ℕ ℝ) u (𝓝 r) →
      ¬ Tendsto (uncurry f) u atTop) :
    ∃ K > 0, ∀ᶠ i in l, ∀ t ∈ Icc x y, f i t ≤ K := by
  obtain ⟨K,hK⟩ := bounded_tail (F := f) (P := fun _ t => t ∈ Icc x y) (l := l)
    (fun u hn ht => by
      obtain ⟨r,hr,he⟩ := section_limit (t := @Prod.snd ℕ ℝ) ht
      exact h u r hr hn he)
  exact ⟨max K 1,lt_max_of_lt_right one_pos,hK.mono fun _ hi _ hh =>
    (hi _ hh).trans (le_max_left _ _)⟩

namespace Series
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} (e : Series l p c Γ b a H z k)
include e
variable {x y : ℝ}

theorem extent (x y : ℝ) :
    ∀ᶠ i in l, ∀ t ∈ Icc x y, At (p i) (c i) (Γ i) t := by
  filter_upwards [(e.seq.central (max (-x) y)).filter_mono e.le] with i hi
  intro t ht
  exact hi t ⟨by linarith only [le_max_left (-x) y,ht.1],ht.2.trans (le_max_right _ _)⟩

theorem divergence_upper (hn : ¬ Saddle b a H) (x y : ℝ) :
    ∃ K > 0, ∀ᶠ i in l, ∀ t ∈ Icc x y,
      d (cfg p c i) (curve p c Γ i) t / vel p c Γ i t ≤ K := by
  apply bounded
  intro u r _ h₁ h₂
  have hd := e.divg h₁ h₂
  rcases (e.drift r).eq_or_lt with hv|hv
  · have hm : r-b < 0 := lt_of_not_ge fun he => hn (e.shape.stop hv.symm he).1
    intro hh
    obtain ⟨j,hj,hj',hj''⟩ := ((hd.eventually_lt_const hm).and
      ((e.seq.control (h₁.mono_right e.le) h₂).and
        (hh.eventually (eventually_ge_atTop 0)))).exists
    exact (div_neg_of_neg_of_pos hj hj'.1.speed).not_ge hj''
  exact not_tendsto_atTop_of_tendsto_nhds (hd.div (e.speed h₁ h₂) hv.ne')

theorem endpoint_flux {r : ℝ} (hr : 0 < a-b*r+z r) :
    Tendsto (fun i => Real.log (vel p c Γ i r)) l (𝓝 (Real.log (a-b*r+z r))) :=
  (e.speed_at r).log hr.ne'

theorem upper (hn : ¬ Saddle b a H) (hxy : x < y) (hy : 0 < a-b*y+z y) :
    ∃ K > 0, ∀ᶠ i in l, deriv (out (p i) (c i) x y) (curve p c Γ i x) ≤ K := by
  obtain ⟨M,hM,he⟩ := e.divergence_upper hn x y
  let R := (y-x)*M
  let A := a-b*x+z x+1
  let B := (a-b*y+z y)/2
  have ha : 0 < A := add_pos_of_nonneg_of_pos (e.drift _) one_pos
  have hb : 0 < B := half_pos hy
  refine ⟨A*Real.exp R/B,by positivity,?_⟩
  filter_upwards [he,e.extent x y,(e.speed_at x).eventually_lt_const (lt_add_one _),
    (e.speed_at y).eventually_const_lt (half_lt_self hy)] with i hi ht hx hy'
  obtain ⟨j,m,hj,hf,_⟩ := jets hxy ht
  have hh := upper_exp (u := fun t => Real.exp (fluxLog (cfg p c i) (curve p c Γ i) j t))
    (K := M) hxy.le (fun t hu => ⟨_,(hj.flux_d hu).exp,by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hi t hu) (Real.exp_pos _).le⟩)
  rw [fluxLog,fluxLog,Real.exp_log (mul_pos (ht y (right_mem_Icc.mpr hxy.le)).speed
    (hj.pos _ (right_mem_Icc.mpr hxy.le))),hj.start,mul_one,
    Real.exp_log (ht _ (left_mem_Icc.mpr hxy.le)).speed] at hh
  rw [← hf,le_div_iff₀ hb,mul_comm]
  exact (mul_le_mul_of_nonneg_right hy'.le (hj.pos _ (right_mem_Icc.mpr hxy.le)).le).trans
    (hh.trans (mul_le_mul_of_nonneg_right hx.le (Real.exp_pos _).le))

end Series

end DH5.Line.Core
end
