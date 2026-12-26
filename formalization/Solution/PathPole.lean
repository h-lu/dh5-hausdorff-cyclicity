module

public import Solution.PathField

/-! ### Algebraic elements have at most polynomial growth on the sampled germ -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Pathway

open Window

variable {t : ℕ → ℝ} {x y : ℝ*}

theorem vanish_of_unbounded (h : ¬ Bdd x) : Lim x⁻¹ 0 := by
  by_contra hn
  have hh := Bdd.inv_of_not_lim hn
  rw [inv_inv] at hh
  exact h hh

theorem sum_small {ι : Type*} {s : Finset ι} {f : ι → ℝ*}
    (h : ∀ i ∈ s, Lim (f i) 0) : Lim (∑ i ∈ s, f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Lim.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [add_zero] using (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem lower_term (ht : Tendsto t atTop (𝓝 0)) (ht' : seq t ≠ 0) (hx : x ≠ 0)
    (h : ∀ n : ℕ, ¬ Bdd (x*seq t^n)) (a : mer t) {i j : ℕ} (hij : i < j) :
    Lim ((a : ℝ*)*x^i/x^j) 0 := by
  obtain ⟨n,hb⟩ := pole ht a
  have hl : Lim x⁻¹ 0 := vanish_of_unbounded (by simpa using h 0)
  have hh := (vanish_of_unbounded (h n)).mul_bdd (hb.mul (hl.pow (j-i-1)).bdd)
  convert hh using 1
  have he : x^j = x^i*x*x^(j-i-1) := by
    rw [← pow_succ,← pow_add]; congr 1; omega
  rw [he,inv_pow]
  field_simp

open Polynomial in
theorem algebraic_pole (ht : Tendsto t atTop (𝓝 0)) (ht' : seq t ≠ 0) (hx : x ∈ fieldOf t) :
    ∃ n : ℕ, Bdd (x*seq t^n) := by
  by_contra! hn
  have h₀ : x ≠ 0 := by
    rintro rfl
    apply hn 0
    rw [zero_mul]; exact Lim.zero.bdd
  obtain ⟨F,hF,he⟩ := mem_algebraicClosure_iff'.mp hx
  change aeval x F = 0 at he
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hF.coeff_natDegree,one_smul] at he
  have hu : Lim ((∑ i ∈ Finset.range F.natDegree, F.coeff i • x^i)/x^F.natDegree) 0 := by
    rw [Finset.sum_div]
    exact sum_small fun i hi => lower_term ht ht' h₀ hn _ (Finset.mem_range.mp hi)
  rw [eq_neg_of_add_eq_zero_left he,neg_div,div_self (pow_ne_zero _ h₀)] at hu
  exact (by norm_num : (-1:ℝ) ≠ 0) (Lim.one.neg.unique hu)

theorem algebraic_flat (ht : Tendsto t atTop (𝓝[≠] 0)) (hx : x ∈ fieldOf t)
    (h : ∀ n : ℕ, Tiny (seq t^n) x) : x = 0 := by
  obtain ⟨ha,hb⟩ := tendsto_nhdsWithin_iff.mp ht
  have ht' : seq t ≠ 0 := seq_ne hb
  obtain ⟨n,hn⟩ := algebraic_pole ha ht' ((fieldOf t).inv_mem hx)
  by_contra he
  have hu := Lim.mul_bdd (h n) hn
  rw [show x/seq t^n*(x⁻¹*seq t^n)=1 by field_simp] at hu
  exact one_ne_zero (Lim.one.unique hu)

end DH5.Pathway
end
