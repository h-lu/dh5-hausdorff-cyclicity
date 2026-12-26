module

public import Solution.LineTests
public import Mathlib.Analysis.Real.Hyperreal

/-! ### A common ordered field for comparing finitely many sequences -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

/- An ultrafilter lets us do the finite simultaneous comparisons as field identities.
Only limits of real sequences will be used. -/
abbrev seq (f : ℕ → ℝ) : ℝ* := Hyperreal.ofSeq f

def Lim (x : ℝ*) (r : ℝ) := Germ.Tendsto (l := (hyperfilter ℕ : Filter ℕ)) x (𝓝 r)
def Bdd (x : ℝ*) := ∃ r, Lim x r
def Tiny (d x : ℝ*) := Lim (x/d) 0

variable {x y z d : ℝ*} {r s : ℝ} {f g : ℕ → ℝ}

theorem seq_eq (h : ∀ᶠ n in atTop, f n = g n) : seq f = seq g :=
  Germ.coe_eq.mpr (h.filter_mono Nat.hyperfilter_le_atTop)

theorem seq_pos (h : ∀ᶠ n in atTop, 0 < f n) : 0 < seq f :=
  Hyperreal.ofSeq_lt_ofSeq.mpr (h.filter_mono Nat.hyperfilter_le_atTop)

theorem seq_ne (h : ∀ᶠ n in atTop, f n ≠ 0) : seq f ≠ 0 := by
  intro he
  have he' : ∀ᶠ n in hyperfilter ℕ, f n = 0 := Germ.coe_eq.mp he
  obtain ⟨_,hu,hv⟩ := (he'.and (h.filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hv hu

theorem seq_lim (h : Tendsto f atTop (𝓝 r)) : Lim (seq f) r :=
  h.mono_left Nat.hyperfilter_le_atTop

namespace Lim
theorem const (r : ℝ) : Lim r r := seq_lim tendsto_const_nhds
theorem zero : Lim 0 0 := const 0
theorem one : Lim 1 1 := const 1
theorem two : Lim 2 2 := const 2
theorem three : Lim 3 3 := const 3
theorem bdd (hx : Lim x r) : Bdd x := ⟨r,hx⟩

theorem unique (h : Lim x r) (k : Lim x s) : r = s :=
  (Hyperreal.stdPart_of_tendsto h).symm.trans (Hyperreal.stdPart_of_tendsto k)

theorem ne (h : Lim x r) (hr : r ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hr (h.unique zero)

theorem add (hx : Lim x r) (hy : Lim y s) : Lim (x+y) (r+s) :=
  Hyperreal.stdPart_map₂ (f := (· + ·)) hx hy (by fun_prop)

theorem sub (hx : Lim x r) (hy : Lim y s) : Lim (x-y) (r-s) :=
  Hyperreal.stdPart_map₂ (f := (· - ·)) hx hy (by fun_prop)

theorem mul (hx : Lim x r) (hy : Lim y s) : Lim (x*y) (r*s) :=
  Hyperreal.stdPart_map₂ (f := (· * ·)) hx hy (by fun_prop)

theorem div (hx : Lim x r) (hy : Lim y s) (hs : s ≠ 0) : Lim (x/y) (r/s) :=
  Hyperreal.stdPart_map₂ (f := (· / ·)) hx hy (by
    unfold Function.uncurry
    exact continuousAt_fst.div continuousAt_snd hs)

theorem neg (hx : Lim x r) : Lim (-x) (-r) :=
  Hyperreal.stdPart_map (f := Neg.neg) (by fun_prop) hx

theorem pow (hx : Lim x r) (n : ℕ) : Lim (x^n) (r^n) :=
  Hyperreal.stdPart_map (f := (·^n)) (by fun_prop) hx

theorem abs (hx : Lim x r) : Lim |x| |r| := by
  obtain ⟨f,rfl⟩ := Hyperreal.ofSeq_surjective x
  have ha : Tendsto f (hyperfilter ℕ) (𝓝 r) := hx
  have he : seq (fun i => |f i|) = |seq f| := rfl
  rw [← he]
  exact ha.abs

theorem squeeze (hx : Lim x 0) (h : |y| ≤ |x|) : Lim y 0 := by
  obtain ⟨f,rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨g,rfl⟩ := Hyperreal.ofSeq_surjective y
  have hf : Tendsto f (hyperfilter ℕ) (𝓝 0) := hx
  have hq : ∀ᶠ n in hyperfilter ℕ, |g n| ≤ |f n| :=
    Hyperreal.ofSeq_le_ofSeq.mp h
  exact abs_bound_zero (by simpa only [abs_zero] using hf.abs) hq
end Lim

end DH5.Window
end
