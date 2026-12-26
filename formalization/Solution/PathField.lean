module

public import Solution.WindowTest
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.FieldTheory.AlgebraicClosure

/-! ### The field of sampled meromorphic germs and its relative algebraic closure -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

def mer (t : ℕ → ℝ) : Subfield ℝ* where
  carrier := {x | ∃ f : ℝ → ℝ, MeromorphicAt f 0 ∧ x = seq (f ∘ t)}
  zero_mem' := ⟨fun _ => 0,analyticAt_const.meromorphicAt,rfl⟩
  one_mem' := ⟨fun _ => 1,analyticAt_const.meromorphicAt,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,hf.mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,hf.neg,rfl⟩
  inv_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨f⁻¹,hf.inv,rfl⟩

abbrev fieldOf (t : ℕ → ℝ) := algebraicClosure (mer t) ℝ*

variable {t : ℕ → ℝ} {x y a b c d : ℝ*}

theorem analytic {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) : seq (f ∘ t) ∈ fieldOf t :=
  (fieldOf t).algebraMap_mem (⟨_,f,h.meromorphicAt,rfl⟩ : mer t)

theorem pole (ht : Tendsto t atTop (𝓝 0)) (x : mer t) :
    ∃ n : ℕ, Bdd ((x : ℝ*)*seq t^n) := by
  obtain ⟨x,f,⟨n,hf⟩,rfl⟩ := x
  simp only [sub_zero,smul_eq_mul] at hf
  refine ⟨n,?_⟩
  rw [mul_comm]
  exact (seq_lim (hf.continuousAt.tendsto.comp ht)).bdd

open Polynomial in
theorem cubic_mem (ha : a ∈ fieldOf t) (hb : b ∈ fieldOf t) (hc : c ∈ fieldOf t)
    (hd : d ∈ fieldOf t) (hx : a+b*x+c*x^2+d*x^3 = 0)
    (hy : ∃ y, a+b*y+c*y^2+d*y^3 ≠ 0) : x ∈ fieldOf t := by
  apply mem_algebraicClosure_iff.mpr
  by_contra hn
  have h := Transcendental.algebraicClosure hn
  let F : Polynomial (fieldOf t) :=
    C ⟨a,ha⟩+C ⟨b,hb⟩*X+C ⟨c,hc⟩*X^2+C ⟨d,hd⟩*X^3
  have he (z : ℝ*) : aeval z F = a+b*z+c*z^2+d*z^3 := by
    simp [F]
  apply h
  refine ⟨F,?_,(he x).trans hx⟩
  obtain ⟨y,hy⟩ := hy
  intro hu
  exact hy ((he y).symm.trans (by rw [hu,map_zero]))

theorem nonzero_poly (h : b ≠ 0) (a c d : ℝ*) : ∃ y, a+b*y+c*y^2+d*y^3 ≠ 0 := by
  by_contra! hn
  apply h
  linear_combination (hn 1)/1 - (hn 0)/2 - (hn 2)/6 - (hn (-1))/3

end DH5.Pathway
end
