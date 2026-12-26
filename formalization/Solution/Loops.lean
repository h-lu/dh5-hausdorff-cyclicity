module

public import Solution.Connector

/-! ### Passage through an arbitrary smooth transverse section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {C : Orbit} {p n : Point} {A : ℝ → Point} {x : ℝ} {P f g h : ℝ → ℝ}

structure Connect (X : QuadField) (A : ℝ → Point) (x : ℝ) (p n : Point)
    (g h : ℝ → ℝ) : Prop where
  out : Route X A (line p n) x g
  back : Route X (line p n) A 0 h
  left : g x = 0
  right : h 0 = x
  factor : ∃ k > 0, deriv g x * det2 (X.eval p) n = k * det2 (X.eval (A x)) (deriv A x)

theorem connections (hC : IsPeriodicOrbit X C) (hp : p ∈ C) (ha : A x ∈ C)
    (hc : ContDiffAt ℝ 2 A x) (hn : det2 (X.eval p) n ≠ 0)
    (hx : det2 (X.eval (A x)) (deriv A x) ≠ 0) :
    ∃ g h, Connect X A x p n g h := by
  obtain ⟨_,ht⟩ := travel_in hC ha hp
  obtain ⟨g,hg,he,hk⟩ := connector ht hc hn
  obtain ⟨_,hu⟩ := travel_in hC hp ha
  have hn' : det2 (((-1:ℝ) • X).eval p) n ≠ 0 := by
    rw [QuadField.eval_smul,neg_one_smul]
    convert! neg_ne_zero.mpr hn using 2; dsimp [det2]; ring
  obtain ⟨r,hr,hr₀,c,hc',hd⟩ := connector hu.reverse hc hn'
  have hne : deriv r x ≠ 0 := by
    have hx' : det2 (((-1:ℝ) • X).eval (A x)) (deriv A x) ≠ 0 := by
      rw [QuadField.eval_smul,neg_one_smul]
      convert! neg_ne_zero.mpr hx using 2; dsimp [det2]; ring
    exact left_ne_zero_of_mul (hd.trans_ne (mul_ne_zero hc'.ne' hx'))
  obtain ⟨h,hi⟩ := hr.1.inverse hne
  have hb := hr.inverse hi
  have hh := hi.inv
  rw [hr₀] at hh hb
  rw [smul_smul,neg_mul_neg,one_mul,one_smul] at hb
  exact ⟨g,h,hg,hb,he,hh,hk⟩

namespace Connect
variable (a : Connect X A x p n g h) (hf : Route X A A x f) (he : f x = x)
include a hf he

theorem go (k : ℕ) : Route X (line p n) (line p n) 0 (g ∘ (f^[k] ∘ h)) := by
  have hh : Route X (line p n) A 0 (f^[k] ∘ h) := by
    induction k with
    | zero => exact a.back
    | succ k ih =>
      have h₁ : Route X A A ((f^[k] ∘ h) 0) f := by
        rw [comp_apply,a.right,iterate_fixed he]; exact hf
      rw [iterate_succ']
      exact h₁.comp ih
  exact (show Route X A (line p n) ((f^[k] ∘ h) 0) g by
    rw [comp_apply,a.right,iterate_fixed he]; exact a.out).comp hh

theorem repeated_jets (hr : Return X C p n P) (k : ℕ) :
    ∃ i : ℕ, 0 < i ∧ deriv g x * ((deriv f x)^k * deriv h 0) = (floquetMultiplier X C)^i ∧
      (floquetMultiplier X C = 1 → deriv f x = 1 →
        dd g x * (deriv h 0)^2 + deriv g x * ((k:ℝ)*dd f x*(deriv h 0)^2 + dd h 0) =
          (i:ℝ) * dd P 0) := by
  have hz : (f^[k] ∘ h) 0 = x := by rw [comp_apply,a.right,iterate_fixed he]
  obtain ⟨i,hi,hd,hd'⟩ := hr.jets (a.go hf he k) (by rw [comp_apply,hz,a.left])
  have hc : C2 f^[k] (h 0) := by rw [a.right]; exact hf.1.iterate he k
  have hg : C2 g ((f^[k] ∘ h) 0) := hz.symm ▸ a.out.1
  have hb : C2 (f^[k] ∘ h) 0 := hc.comp 0 a.back.1
  rw [d_comp hg hb,hz,d_comp hc a.back.1,a.right,d_iterate hf.1 he] at hd
  refine ⟨i,hi,hd,fun hh hk => ?_⟩
  have hd'' := hd' hh
  rw [dd_comp hg hb,hz,d_comp hc a.back.1,dd_comp hc a.back.1,a.right,d_iterate hf.1 he,
    dd_iterate hf.1 he hk,hk,one_pow,one_mul,one_mul] at hd''
  exact hd''

theorem nonattracting (hr : Return X C p n P) (hm : 1 ≤ floquetMultiplier X C) :
    1 ≤ deriv f x := by
  have hb (k : ℕ) : 1 ≤ deriv g x * ((deriv f x)^k * deriv h 0) := by
    obtain ⟨_,_,hd,_⟩ := a.repeated_jets hf he hr k
    rw [hd]; exact one_le_pow₀ hm
  have h₀ := hb 0
  have h₁ := hb 1
  rw [pow_zero,one_mul] at h₀
  rw [pow_one,mul_left_comm] at h₁
  have hp := pos_of_mul_pos_left (zero_lt_one.trans_le h₁) (zero_le_one.trans h₀)
  by_contra! hl
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl
  have ht' := (ht.mul_const (deriv h 0)).const_mul (deriv g x)
  have h₀' := ge_of_tendsto' ht' hb
  norm_num at h₀'

theorem neutral (hr : Return X C p n P) (hm : floquetMultiplier X C = 1) :
    deriv f x = 1 := by
  obtain ⟨_,_,h₀,_⟩ := a.repeated_jets hf he hr 0
  obtain ⟨_,_,h₁,_⟩ := a.repeated_jets hf he hr 1
  rw [hm,one_pow,pow_zero,one_mul] at h₀
  rw [hm,one_pow,pow_one,mul_left_comm,h₀,mul_one] at h₁
  exact h₁

theorem sign (hr : Return X C p n P) (hm : floquetMultiplier X C = 1)
    (hs : 0 < deriv g x * dd f x) : 0 < dd P 0 := by
  obtain ⟨_,_,h₀,_⟩ := a.repeated_jets hf he hr 0
  rw [hm,one_pow,pow_zero,one_mul] at h₀
  have hn := right_ne_zero_of_mul (h₀.trans_ne one_ne_zero)
  have hv := mul_pos hs (sq_pos_of_ne_zero hn)
  obtain ⟨k,hk⟩ := exists_nat_gt
    ((-(dd g x * (deriv h 0)^2 + deriv g x * dd h 0))/(deriv g x * dd f x * (deriv h 0)^2))
  rw [div_lt_iff₀ hv] at hk
  obtain ⟨i,hi,_,hi'⟩ := a.repeated_jets hf he hr k
  apply pos_of_mul_pos_right _ (Nat.cast_nonneg (α := ℝ) i)
  rw [← hi' hm (a.neutral hf he hr hm)]
  linarith only [hk]

end Connect
end DH5
end
