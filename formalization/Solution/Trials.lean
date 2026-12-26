module

public import Solution.StrictReturn
public import Solution.Relative

/-! ### Sequences on which both line polynomials vanish -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart Infinity

def gap (p : ℕ → Params) (c : ℕ → ℝ) (C : ℕ → Orbit) (u : ℕ → Cuts) :=
  fun i => delta (p i) (c i) (C i) (u i)

structure Trial (l : Filter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (C : ℕ → Orbit)
    (u : ℕ → Cuts) (z m f g : ℕ → ℝ → ℝ) (s : ℝ) : Prop where
  le : l ≤ atTop
  data : Series p C u
  line : Tendsto c l (𝓝 1)
  sharp : ∀ᶠ i in l, Sharp (p i) (c i) (C i) (u i) (z i) (m i) (f i) (g i)
  slope : Tendsto (fun i => (u i).s) l (𝓝 s)

theorem trials {p : ℕ → Params} {c : ℕ → ℝ} {C : ℕ → Orbit}
    (hp : Bad p C) (hc : Tendsto c atTop (𝓝 1)) (hl : ∀ᶠ i in atTop, LSimple (p i) (c i))
    {l : Ultrafilter ℕ} (hle : (l : Filter ℕ) ≤ atTop)
    (he : ∀ᶠ i in l, G (p i) (c i) = 0) :
    ∃ u z m f g s, Trial l p c C u z m f g s := by
  obtain ⟨u,hu⟩ := hp.cuts
  obtain ⟨z,m,hm⟩ := hu.compared
  have hh : ∀ᶠ i in l, ∃ f g, Sharp (p i) (c i) (C i) (u i) (z i) (m i) f g := by
    filter_upwards [he,hm.filter_mono hle,(ready hu hc hl).filter_mono hle,
      (top_control hu hc hl).filter_mono hle,(side_control hu hc).filter_mono hle,
      ((size_lim hu).eventually_lt_const (by norm_num : (0:ℝ)<1/100000)).filter_mono hle]
      with i hi h₁ h₂ h₃ h₄ h₅
    have hx : Exact (p i) (c i) (C i) (u i) (z i) (m i) := ⟨h₁,h₂,hi⟩
    obtain ⟨f,hf⟩ := hx.incoming h₃
    obtain ⟨g,hg⟩ := hx.outgoing (h₄ hi)
    exact ⟨f,g,hx,hf,hg,h₅.le⟩
  obtain ⟨f,hf⟩ := select_tail hh
  obtain ⟨g,hg⟩ := select_tail hf
  obtain ⟨s,hs⟩ := finite_limit (l := l) (f := fun i => (u i).s) (K := 2)
    (hg.mono fun _ h => by rw [abs_of_pos h.joins.outlet.s_pos]; exact h.joins.outlet.upper)
  exact ⟨u,z,m,f,g,s,hle,hu,hc.mono_left hle,hg,hs⟩

namespace Trial
open Infinity Chart
variable {l : Filter ℕ} {p : ℕ → Params} {c : ℕ → ℝ} {C : ℕ → Orbit}
    {u : ℕ → Cuts} {z m f g : ℕ → ℝ → ℝ} {s : ℝ} (h : Trial l p c C u z m f g s)
include h

theorem seq : Sequence p C 0 := h.data.data.bad.toSequence

theorem distances : Distances l (gap p c C u) := by
  filter_upwards [h.sharp] with i hi
  refine ⟨hi.delta_pos,?_⟩
  unfold gap
  linarith only [hi.shift.1,hi.ref.c_range.2,hi.joins.pos]

theorem small : Tendsto (fun i => (u i).w) l (𝓝 0) := h.data.small.mono_left h.le
theorem right : Tendsto (fun i => (u i).r) l (𝓝 1) := h.data.data.slope.mono_left h.le
theorem left : Tendsto (fun i => (u i).l) l (𝓝 s) := by
  have ht := (h.data.nearby.mono_left h.le).mul h.slope
  rw [one_mul] at ht
  exact ht.congr' (h.sharp.mono fun _ hi => div_mul_cancel₀ _ hi.joins.outlet.s_pos.ne')

theorem short : Tendsto (fun i => ((u i).r-c i)/gap p c C u i) l (𝓝 0) := by
  have ht := h.small.const_mul 32
  rw [mul_zero] at ht
  apply abs_bound_zero ht
  filter_upwards [h.sharp] with i hi
  rw [gap,abs_of_pos (div_pos (sub_pos.mpr hi.gt) hi.delta_pos),div_le_iff₀ hi.delta_pos]
  exact hi.short_r

theorem poly : Tendsto (fun i => G (p i) (u i).r / gap p c C u i) l (𝓝 0) := by
  have hs := ((Bottom.size_zero h.seq).mono_left h.le).const_mul 5000
  rw [mul_zero] at hs
  have hh : Tendsto (fun i => Q (p i) (c i) (u i).r) l (𝓝 0) := by
    apply abs_bound_zero hs
    filter_upwards [h.sharp] with i hi
    exact (polynomial hi.ref.abs_c (by rw [abs_of_pos hi.joins.ends.r_pos]
                                       exact hi.joins.range.2.trans (by norm_num))).1
  have ht := h.short.mul hh
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [h.sharp] with i hi
  rw [factor,hi.zero,zero_add,div_mul_eq_mul_div]

end Trial

end DH5.Guide
end
