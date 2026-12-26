module

public import Solution.Limits

/-! ### Real roots of cubics tending to a linear function -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace DH5

def cubic (a b c d s : ℝ) := a + b*s + c*s^2 + d*s^3

namespace cubic

def slope (b c d s t : ℝ) := b+c*(s+t)+d*(s^2+s*t+t^2)

theorem secant (a b c d s t : ℝ) :
    cubic a b c d s - cubic a b c d t = (s-t)*slope b c d s t := by
  unfold cubic slope; ring

theorem deriv (a b c d s : ℝ) : _root_.deriv (cubic a b c d) s = slope b c d s s := by
  have h := hasDerivAt_id' s
  have hd := (((h.const_mul b).const_add a).add ((h.pow 2).const_mul c)).add ((h.pow 3).const_mul d)
  refine hd.deriv.trans ?_
  unfold slope
  ring

theorem cont (a b c d : ℝ) : Continuous (cubic a b c d) := by unfold cubic; fun_prop

theorem root {a b c d : ℕ → ℝ} {f : ℕ → ℝ → ℝ} {x : ℝ}
    (he : ∀ i s, f i s = cubic (a i) (b i) (c i) (d i) s)
    (ha : Tendsto a atTop (𝓝 (-x))) (hb : Tendsto b atTop (𝓝 1))
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hx : |x| ≤ 1) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 x) ∧ ∀ᶠ i in atTop,
      f i (r i) = 0 ∧ _root_.deriv (f i) (r i) ≠ 0 ∧
      ∀ t, |t| ≤ 3 → f i t = 0 → t = r i := by
  have hlim (s : ℝ) : Tendsto (fun i => f i s) atTop (𝓝 (-x+s)) := by
    simp_rw [he]
    simpa [cubic] using! ((ha.add (hb.mul_const s)).add (hc.mul_const (s^2))).add
      (hd.mul_const (s^3))
  have hs : ∀ᶠ i in atTop, ∀ z ∈ Icc (-3:ℝ) 3 ×ˢ Icc (-3:ℝ) 3,
      1/2 < slope (b i) (c i) (d i) z.1 z.2 := by
    apply eventually_compact (isCompact_Icc.prod isCompact_Icc)
    intro z _
    let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
    have hf : Tendsto Prod.fst l atTop := tendsto_fst
    have hg : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
    have hv := (hb.comp hf).add ((hc.comp hf).mul (hg.fst_nhds.add hg.snd_nhds))
    have hu := hv.add ((hd.comp hf).mul
      (((hg.fst_nhds.pow 2).add (hg.fst_nhds.mul hg.snd_nhds)).add (hg.snd_nhds.pow 2)))
    simp only [zero_mul,add_zero] at hu
    exact hu.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have hr : ∀ᶠ i in atTop, ∃ t ∈ Icc (-3:ℝ) 3, f i t = 0 := by
    filter_upwards [(hlim (-3)).eventually_lt_const (by linarith only [hx₁] : -x+-3 < 0),
      (hlim 3).eventually_const_lt (by linarith only [hx₂] : 0 < -x+3)] with i hi hj
    have hf : Continuous (f i) := by rw [funext (he i)]; exact cont _ _ _ _
    exact intermediate_value_Icc (by norm_num : (-3:ℝ) ≤ 3) hf.continuousOn ⟨hi.le,hj.le⟩
  obtain ⟨r,hr⟩ := select_tail hr
  refine ⟨r,?_,?_⟩
  · apply tendsto_sum_zero (tendsto_const_nhds (x := x))
    apply abs_bound_zero (f := fun i => 2*|f i x|)
    · simpa using (hlim x).abs.const_mul 2
    filter_upwards [hr,hs] with i hi hj
    have hk := hj (r i,x) ⟨hi.1,by exact ⟨by linarith,by linarith⟩⟩
    dsimp only at hk
    have hl := secant (a i) (b i) (c i) (d i) (r i) x
    rw [← he,← he,hi.2,zero_sub] at hl
    have hm := congrArg abs hl
    rw [abs_neg,abs_mul,abs_of_pos (show 0 < slope (b i) (c i) (d i) (r i) x by linarith)] at hm
    linarith only [hm,mul_le_mul_of_nonneg_left hk.le (abs_nonneg (r i-x))]
  filter_upwards [hr,hs] with i hi hj
  refine ⟨hi.2,?_,fun t ht h₀ => ?_⟩
  · rw [funext (he i),deriv]
    exact (lt_trans (by norm_num : (0:ℝ) < 1/2) (hj (r i,r i) ⟨hi.1,hi.1⟩)).ne'
  have hl := secant (a i) (b i) (c i) (d i) t (r i)
  rw [← he,← he,hi.2,h₀,sub_self] at hl
  exact sub_eq_zero.mp ((mul_eq_zero.mp hl.symm).resolve_right
    (lt_trans (by norm_num : (0:ℝ) < 1/2) (hj (t,r i) ⟨abs_le.mp ht,hi.1⟩)).ne')

end cubic
end DH5
end
