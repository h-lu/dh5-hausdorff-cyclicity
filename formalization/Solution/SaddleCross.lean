module

public import Solution.Saddle

/-! ### Concentration of the transition at the limiting abscissa -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

structure Crossing (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (b a H : ℝ) (z g : ℝ → ℝ) (x y : ℝ) (r : ℕ → ℝ) : Prop extends Series l p c Γ b a H z g where
  saddle : Saddle b a H
  left : x < a/b
  right : a/b < y
  hit : ∀ᶠ i in l, r i ∈ Icc x y ∧ grad p c Γ i (r i) = b

theorem Series.crossing {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H x y : ℝ} {z g : ℝ → ℝ} (e : Series l p c Γ b a H z g)
    (hs : Saddle b a H) (hx : x < a/b) (hy : a/b < y) :
    ∃ r, Crossing l p c Γ b a H z g x y r := by
  have h₁ := e.lk x
  rw [e.shape.branch hs x hx] at h₁
  have h₂ := e.lk y
  have h₃ : ∀ᶠ i in l, ∃ t ∈ Icc x y, grad p c Γ i t = b := by
    filter_upwards [h₁.eventually_lt_const hs.1,
      h₂.eventually_const_lt (e.shape.leave hs _ hy),e.extent x y] with i hi hj he
    exact intermediate_value_Icc (hx.trans hy).le (arc (hx.trans hy) he).continuous_k
      ⟨hi.le,hj.le⟩
  obtain ⟨r,hr⟩ := select_tail h₃
  exact ⟨r,e,hs,hx,hy,hr⟩

namespace Crossing
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c r : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H x y : ℝ} {z g : ℝ → ℝ} (e : Crossing l p c Γ b a H z g x y r)
include e

theorem span : x < y := e.left.trans e.right

theorem lr : Tendsto r l (𝓝 (a/b)) := by
  obtain ⟨t,ht,hh⟩ := section_limit (e.hit.mono fun _ hi => hi.1)
  have he : t = a/b := by
    rcases lt_trichotomy t (a/b) with h|h|h
    · exfalso
      obtain ⟨w,hw,hv⟩ := exists_between h
      have hg := e.lk w
      rw [e.shape.branch e.saddle w hv] at hg
      obtain ⟨i,hi,h₁,h₂,h₃⟩ := (e.hit.and ((e.extent x y).and
        ((hh.eventually_lt_const hw).and (hg.eventually_lt_const e.saddle.1)))).exists
      exact h₃.not_ge (hi.2 ▸ (arc e.span h₁).mono hi.1
        ⟨ht.1.trans hw.le,(hv.trans e.right).le⟩ h₂.le)
    · exact h
    exfalso
    obtain ⟨w,hw,hv⟩ := exists_between h
    obtain ⟨i,hi,h₁,h₂,h₃⟩ := (e.hit.and ((e.extent x y).and
      ((hh.eventually_const_lt hv).and ((e.lk w).eventually_const_lt
        (e.shape.leave e.saddle _ hw))))).exists
    exact h₃.not_ge (((arc e.span h₁).mono
      ⟨(e.left.trans hw).le,hv.le.trans ht.2⟩ hi.1 h₂.le).trans_eq hi.2)
  rwa [he] at hh

theorem small : Tendsto (fun i => vel p c Γ i (r i)) l (𝓝 0) := by
  have ht := e.speed tendsto_id e.lr
  rw [e.shape.at_saddle e.saddle,mul_div_cancel₀ _ e.saddle.1.ne',sub_self,zero_add] at ht
  exact ht

theorem narrow : Tendsto (fun i => -Real.log (vel p c Γ i (r i))) l atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨e.small,((e.extent x y).and e.hit).mono fun _ hi =>
      (hi.1 _ hi.2.1).speed⟩))

theorem endpoint {t : ℝ} (ht : t ≠ a/b) : 0 < a-b*t+z t :=
  (e.shape.drift t).lt_of_ne fun he => ht (e.shape.saddle_stop e.saddle he.symm).1

end Crossing

end DH5.Line.Core
end
