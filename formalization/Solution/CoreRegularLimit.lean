module

public import Solution.CoreRegular

/-! ### Bounds for the regular transition in the coordinates of the two flights -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

structure Bridge (p : Params) (c : ℝ) (Γ : Orbit) (x y K : ℝ) : Prop where
  route : Route (normalField p) (point p c x) (point p c y) (graph p c Γ x) (out p c x y)
  endpoint : out p c x y (graph p c Γ x) = graph p c Γ y
  pos : 0 < deriv (out p c x y) (graph p c Γ x)
  first : |Real.log (deriv (out p c x y) (graph p c Γ x))| ≤ K
  second : |bend (out p c x y) (graph p c Γ x)| ≤ K
  match_h : 0 ≤ h p c → Real.log (deriv (out p c x y) (graph p c Γ x)) +
    Real.log (graph p c Γ x)-Real.log (graph p c Γ y) ≤
      K*max (graph p c Γ x) (graph p c Γ y)

namespace Series
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} (e : Series l p c Γ b a H z k)
include e

theorem terms_limit (h : Regular b a H) {ι : Type} {u : Ultrafilter ι} {n : ι → ℕ}
    {t : ι → ℝ} {r : ℝ} (hn : Tendsto n u l) (ht : Tendsto t u (𝓝 r)) :
    Tendsto (fun j => terms (cfg p c (n j)) (t j) (curve p c Γ (n j) (t j)))
      u (𝓝 (|r|+|-2*r|+|r|)) := by
  have hz := e.Z hn ht
  have hv := e.speed hn ht
  have hw := e.vertical hn ht
  rw [e.shape.straight h] at hz hv
  rw [h.1,h.2.1,zero_mul,sub_zero,add_zero] at hv
  have hh : Tendsto (fun j => (cfg p c (n j)).H) u (𝓝 0) := h.2.2 ▸ e.lH.comp hn
  have hf := ((ht.mul hz).add hh).div hv one_ne_zero
  rw [mul_zero,zero_add,zero_div] at hf
  have hg := (ht.sub (hw.mul hf)).div hv one_ne_zero
  rw [one_mul,sub_zero,div_one] at hg
  have hc := e.seq.Csmall.comp (hn.mono_right e.le)
  have he := (((hc.mul hf).add (hw.mul hg)).const_mul (-2)).div hv one_ne_zero
  rw [mul_zero,one_mul,zero_add,div_one] at he
  simpa only [one_mul,one_pow,div_one] using! (hg.abs.add he.abs).add
    (((hw.mul ht).div (hv.pow 2) (by norm_num)).abs)

theorem bridge (h : Regular b a H) {x y : ℝ} (hxy : x < y) :
    ∃ K > 0, ∀ᶠ i in l, Bridge (p i) (c i) (Γ i) x y K := by
  obtain ⟨R,hR,ht⟩ := bounded (l := l) (x := x) (y := y)
    (f := fun i t => terms (cfg p c i) t (curve p c Γ i t))
    (fun _ _ _ hn hh => not_tendsto_atTop_of_tendsto_nhds (e.terms_limit h hn hh))
  have hv : ∀ᶠ i in l, ∀ t ∈ Icc x y, 0 ≤ w (cfg p c i) (curve p c Γ i) t := by
    apply uniform
    exact fun _ _ _ hn hh => ((e.vertical hn hh).eventually_const_lt one_pos).mono fun _ h' => h'.le
  let S := (y-x)*R
  let K := max S ((y-x)*(R*Real.exp S))
  have hs : S ≤ K := le_max_left _ _
  refine ⟨K,(mul_pos (sub_pos.mpr hxy) hR).trans_le hs,?_⟩
  filter_upwards [ht,hv,e.extent x y,e.seq.scales.filter_mono e.le] with i hi hw ha hu
  have he := effect hxy ha
  obtain ⟨j,m,hj,hf,hb⟩ := jets hxy ha
  refine ⟨he.route,he.endpoint,he.pos,?_,?_,?_⟩
  · rw [← hf]
    exact (hj.first hi (right_mem_Icc.mpr hxy.le)).trans hs
  · rw [← hb]
    exact (hj.second hR hi).trans (le_max_right _ _)
  intro hh
  rw [← hf]
  have hb' := hj.relative hR hi hw (div_nonneg hh (pow_pos hu.pos 3).le)
  rw [← mul_assoc] at hb'
  exact hb'.trans (mul_le_mul_of_nonneg_right hs
    (le_max_of_le_left (ha x (left_mem_Icc.mpr hxy.le)).pos.le))

end Series

end DH5.Line.Core
end
