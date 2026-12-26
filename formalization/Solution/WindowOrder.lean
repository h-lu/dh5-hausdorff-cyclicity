module

public import Solution.WindowLimit

/-! ### Bounded ratios and negligible errors -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {x y z d w : ℝ*} {r s : ℝ}

theorem Lim.mul_bdd (hx : Lim x 0) (hy : Bdd y) : Lim (x*y) 0 := by
  obtain ⟨s,hs⟩ := hy
  simpa only [zero_mul] using hx.mul hs

namespace Bdd
theorem of_le {K : ℝ} (h : |x| ≤ (K : ℝ*)) : Bdd x := by
  obtain ⟨f,rfl⟩ := Hyperreal.ofSeq_surjective x
  have he : ∀ᶠ n in hyperfilter ℕ, |f n| ≤ K := Hyperreal.ofSeq_le_ofSeq.mp h
  exact finite_limit he

theorem of_abs (h : |x| ≤ |y|) (hy : Bdd y) : Bdd x := by
  obtain ⟨s,hs⟩ := hy
  exact of_le (h.trans ((Hyperreal.tendsto_iff_forall.mp hs.abs).2 (|s|+1) (by linarith)))

theorem add (hx : Bdd x) (hy : Bdd y) : Bdd (x+y) :=
  (hx.choose_spec.add hy.choose_spec).bdd
theorem sub (hx : Bdd x) (hy : Bdd y) : Bdd (x-y) :=
  (hx.choose_spec.sub hy.choose_spec).bdd
theorem mul (hx : Bdd x) (hy : Bdd y) : Bdd (x*y) :=
  (hx.choose_spec.mul hy.choose_spec).bdd
theorem div (hx : Bdd x) (hy : Lim y s) (hs : s ≠ 0) : Bdd (x/y) :=
  (hx.choose_spec.div hy hs).bdd
theorem pow (hx : Bdd x) (n : ℕ) : Bdd (x^n) := (hx.choose_spec.pow n).bdd
theorem neg (hx : Bdd x) : Bdd (-x) := hx.choose_spec.neg.bdd
theorem abs (hx : Bdd x) : Bdd |x| := hx.choose_spec.abs.bdd

theorem inv_of_not_lim (h : ¬ Lim x 0) : Bdd x⁻¹ := by
  obtain ⟨f,rfl⟩ := Hyperreal.ofSeq_surjective x
  rcases finite_or_infinite (hyperfilter ℕ) (fun n => (f n)⁻¹) with hh|hh
  · exact hh
  have hi := hh.inv_tendsto_atTop
  change Tendsto (fun n => |(f n)⁻¹|⁻¹) (hyperfilter ℕ) (𝓝 0) at hi
  simp only [abs_inv,inv_inv] at hi
  exact (h ((tendsto_zero_iff_abs_tendsto_zero f).mpr hi)).elim
end Bdd

namespace Tiny
theorem zero (d : ℝ*) : Tiny d 0 := by simp only [Tiny,zero_div]; exact Lim.zero
theorem add (hx : Tiny d x) (hy : Tiny d y) : Tiny d (x+y) := by
  rw [Tiny,add_div]
  simpa only [add_zero] using Lim.add hx hy
theorem sub (hx : Tiny d x) (hy : Tiny d y) : Tiny d (x-y) := by
  rw [Tiny,sub_div]
  simpa only [sub_zero] using Lim.sub hx hy
theorem neg (hx : Tiny d x) : Tiny d (-x) := by
  rw [Tiny,neg_div]
  simpa only [neg_zero] using Lim.neg hx
theorem mul (hx : Tiny d x) (hy : Bdd y) : Tiny d (x*y) := by
  rw [Tiny,mul_div_right_comm]
  exact Lim.mul_bdd hx hy
theorem left (hx : Tiny d x) (hy : Bdd y) : Tiny d (y*x) := by
  rw [mul_comm]; exact hx.mul hy
theorem div (hx : Tiny d x) (hy : Lim y s) (hs : s ≠ 0) : Tiny d (x/y) := by
  rw [Tiny,div_right_comm]
  simpa only [zero_div] using Lim.div hx hy hs
theorem smaller (hx : Tiny d x) (h : |y| ≤ |x|) : Tiny d y :=
  Lim.squeeze hx (by rw [abs_div,abs_div]; exact div_le_div_of_nonneg_right h (abs_nonneg _))
theorem scale (hx : Tiny d x) (hd : d ≠ 0) (h : Bdd (d/w)) : Tiny w x := by
  have he := Lim.mul_bdd hx h
  rwa [div_mul_div_cancel₀ hd] at he
theorem lim (hx : Tiny d x) (hd : d ≠ 0) (h : Bdd d) : Lim x 0 := by
  have he := Lim.mul_bdd hx h
  rwa [div_mul_cancel₀ _ hd] at he
theorem self (hd : d ≠ 0) : ¬ Tiny d d := by
  rw [Tiny,div_self hd]
  exact fun h => one_ne_zero (Lim.one.unique h)
theorem reverse (h : ¬ Tiny d x) : Bdd (d/x) := by
  simpa only [inv_div] using Bdd.inv_of_not_lim (x := x/d) h
theorem ne (h : ¬ Tiny d x) : x ≠ 0 := by
  rintro rfl; exact h (zero d)
end Tiny

end DH5.Window
end
