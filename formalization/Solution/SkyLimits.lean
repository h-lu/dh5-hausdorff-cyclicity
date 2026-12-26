module

public import Solution.SkyGain
public import Solution.BottomUniform

/-! ### Uniform estimates for upper passages along a sequence of marked curves -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Sky

variable {p : ℕ → Params} {c : ℕ → ℝ} {Γ : ℕ → Orbit} (e : Along p Γ c)
include e

theorem Along.regular : ∀ᶠ i in atTop, Chart.Regular (p i) (Γ i) := by
  apply all_ultra
  intro l hl
  obtain ⟨_,_,_,_,_,hu⟩ := Chart.select_family e.seq.norm e.seq.orbit e.seq.coeff hl
  exact hu.reg

theorem Along.direction (s : ℝ) :
    Tendsto (fun i => Sky.direction (p i) (c i) s) atTop (𝓝 (-s-1,1)) := by
  have he : Tendsto (fun i => E (p i) (c i)) atTop (𝓝 1) := by
    obtain ⟨_,h₂,hδ⟩ := e.seq.limit (Or.inr rfl)
    simpa [E] using! (h₂.const_add 1).add (hδ.mul e.lim.root)
  have ht := ((he.mul e.lim.base).const_sub (-s)).div e.lim.slope one_ne_zero
  simpa [Sky.direction,back,S] using! ht.prodMk_nhds ((e.lim.root.mul ht).add e.lim.base)

theorem Along.radius (s : ℝ) :
    ∃ K > 0, ∀ᶠ i in atTop, invRadius (p i) (c i) (Γ i) s ≤ K := by
  have hv := e.direction s
  refine ⟨12*(|-s-1|+1)+2*2,by positivity,?_⟩
  filter_upwards [e.simple,e.regular,hv.fst_nhds.abs.eventually_lt_const (lt_add_one _),
    hv.snd_nhds.abs.eventually_lt_const (by norm_num : |(1:ℝ)|<2)] with i hi hr h₁ h₂
  obtain ⟨n,hn⟩ := support_exists hr.orbit (hit hi hr.orbit s)
  rw [← contact hi hr.orbit hn,form]
  apply add_le_add
  · apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (hr.bound _ _ hn) h₁.le (abs_nonneg _) (by norm_num)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (Chart.abs_snd hr.orbit.2 hr.small hn) h₂.le (abs_nonneg _) (by norm_num)

theorem Along.k : Tendsto (fun i => Sky.k (p i) (c i)) atTop (𝓝 1) := by
  simpa [Sky.k] using! e.lim.quad.const_sub 1

theorem Along.center : Tendsto (fun i => Sky.center (p i) (c i)) atTop (𝓝 (-1)) := by
  simpa [Sky.center] using! e.lim.cross.neg.div (e.k.const_mul 2) (by norm_num)

theorem Along.proximity (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-M) M,
      |lin (p i) (c i) s-Sky.quad (p i) (c i) s| ≤ ε ∧ |error (p i) (c i) s| ≤ ε := by
  apply eventually_compact isCompact_Icc
  intro s _
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 s
  have hi : Tendsto Prod.fst l atTop := tendsto_fst
  have hs : Tendsto Prod.snd l (𝓝 s) := tendsto_snd
  have hh := e.lim.height.comp hi
  have hq := (((e.k.comp hi).mul (hs.pow 2)).add ((e.lim.cross.comp hi).mul hs)).sub
    (e.lim.pure.comp hi)
  have hl := (((hs.add_const 1).add hh).pow 2).add ((e.seq.norm.2.1.comp hi).pow 2)
  have h₁ := (hl.sub hq).abs
  have h₂ := ((hs.mul (hq.sub hl)).add (hh.mul hq)).abs
  have hk : (s+1+0)^2+(0:ℝ)^2=1*s^2+2*s- -1 := by ring
  rw [hk,sub_self,abs_zero] at h₁
  rw [hk,sub_self,mul_zero,zero_mul,add_zero,abs_zero] at h₂
  exact ((h₁.eventually_lt_const he).and (h₂.eventually_lt_const he)).mono
    fun _ h => ⟨h.1.le,h.2.le⟩

end DH5.Line
end
