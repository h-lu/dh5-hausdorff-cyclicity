module

public import Solution.Sweep

/-! ### Compactness up to any given orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}

open Profile

theorem extract {ι : Type*} {l : Ultrafilter ι} {s : ι → ℝ} (h : ∀ᶠ i in l, s i ∈ A.dom) :
    ∃ β R, β ∈ Icc A.L A.U ∧ Closed (A.Y β) A.m A.σ R ∧
      Tendsto (fun i => A.g (s i)) l (𝓝 β) ∧ Tendsto s l (𝓝 (R down)⁻¹) ∧
      ∀ v, Tendsto (fun i => rad (A.cy (s i)) A.m v) l (𝓝 (R v)) := by
  obtain ⟨β,hβ,hh⟩ := (isCompact_Icc (a := A.L) (b := A.U)).ultrafilter_le_nhds
    (Ultrafilter.map (A.g ∘ s) l) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact h.mono fun _ hi => (mark hi).angle)
  rw [Ultrafilter.coe_map] at hh
  have hb : Tendsto (A.g ∘ s) l (𝓝 β) := hh
  let r := fun i => rad (A.cy (s i)) A.m
  let Y := A.Y ∘ A.g ∘ s
  have hp : ∀ᶠ i in l, Profile (Y i) A.m (r i) ∧ SmallRadius (r i) :=
    h.mono fun _ hi => ⟨(mark hi).profile,(mark hi).small⟩
  obtain ⟨R,ht⟩ := Profile.subsequence hp
  have hc := Profile.limit (((spin_cont A.X A.σ).tendsto _).comp hb)
    (hp.and (h.mono fun _ hi => (mark hi).full)) ht
  have hn : R down ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hc.small.2).ne'
  exact ⟨β,R,hβ,hc,hb,((ht down).inv₀ hn).congr' (h.mono fun _ hi => (mark hi).at_x),ht⟩

theorem limit_mark {ι : Type*} {l : Ultrafilter ι} {s : ι → ℝ} (h : ∀ᶠ i in l, s i ∈ A.dom)
    (k : A.Mark y α C) (hs : ∀ᶠ i in l, s i ≤ y) :
    ∃ x, x ∈ A.dom ∧ x ≤ y ∧ Tendsto s l (𝓝 x) ∧
      Tendsto (fun i => A.g (s i)) l (𝓝 (A.g x)) ∧
      ∀ v, Tendsto (fun i => rad (A.cy (s i)) A.m v) l (𝓝 (rad (A.cy x) A.m v)) := by
  obtain ⟨β,R,hβ,hc,hb,ht,hr⟩ := extract h
  have hu : ∀ v, rad C A.m v ≤ R v := fun v => ge_of_tendsto (hr v)
    ((h.and hs).mono fun _ hi => (mark hi.1).ordered k hi.2 v)
  have hf := hc.capped A.sign A.zero k.cycle.1 hu
  obtain ⟨D,hd,he⟩ := hc.realize hf A.sign (rotated_zero A.zero _)
  have hh : A.Mark (R down)⁻¹ β D := ⟨hβ,hd,by rw [span,he]⟩
  exact ⟨_,hh.mem,le_of_tendsto ht hs,ht,by rw [hh.value]; exact hb,
    by rw [hh.image,he]; exact hr⟩

theorem compact (hy : y ∈ A.dom) : IsCompact (A.dom ∩ Iic y) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hl
  have h : ∀ᶠ x in l, x ∈ A.dom ∧ x ≤ y := le_principal_iff.mp hl
  obtain ⟨x,hx,hxy,hs,_⟩ := limit_mark (s := id) (h.mono fun _ h => h.1) (mark hy)
    (h.mono fun _ h => h.2)
  exact ⟨x,⟨hx,hxy⟩,tendsto_id'.mp hs⟩

end DH5.Sweep
end
