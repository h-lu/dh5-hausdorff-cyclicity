module

public import Solution.Parallel

/-! ### Excluding the vertical sector before passing to a finite slope -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Pre
variable {p : Params} {C : Orbit} {w : Point} {k : ℝ}

theorem Good.vertical {b : Bool} (hg : Good p C) {x : ℝ} (hx : |x| ≤ 1) :
    poly p b (p.ε*x) 1 ≠ 0 := by
  intro h
  have hw : (x,(1:ℝ)) ≠ (0:Point) := by simp
  obtain ⟨k,hk⟩ := aligned hg.eps b hw h
  have hb := hg.coarse hw hx (by simp) hk
  have he : |(W p b (x,1)).2| ≤ 2 := by
    cases b
    · simp only [W,Bool.false_eq_true,↓reduceIte,A,Prod.snd_neg,abs_neg]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos hg.eps,abs_one]
      linarith only [mul_le_of_le_one_right hg.eps.le hx,hg.small]
    · norm_num [W]
  have hf : |(Q p (x,1)).2| ≤ 3*p.ε * 2 := by
    rw [hk,Prod.smul_snd,smul_eq_mul,abs_mul]
    exact mul_le_mul hb he (abs_nonneg _) (by linarith [hg.eps])
  have ha : |p.a₀*p.ε^2*x^2| ≤ 1/8 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans hg.a
  have hc : |p.a₁*p.ε*x| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hg.b
  simp only [Q,one_pow,mul_one] at hf
  linarith only [(abs_le.mp hf).2,(abs_le.mp ha).1,(abs_le.mp hc).1,(abs_le.mp hg.c).1,hg.small]

theorem Good.finite (hg : Good p C) {b : Bool} {u v : ℝ} (hne : u ≠ 0 ∨ v ≠ 0)
    (h : poly p b u v = 0) : u ≠ 0 ∧ |p.ε*(v/u)| ≤ 1 := by
  have hε := hg.eps
  have hl : |p.ε*v| < |u| := by
    by_contra! hh
    have hv : v ≠ 0 := by
      intro e
      rw [e,mul_zero,abs_zero] at hh
      exact (hne.resolve_right (not_not.mpr e)) (abs_nonpos_iff.mp hh)
    let x := u/(p.ε*v)
    have hx : |x| ≤ 1 := by
      rw [abs_div,div_le_iff₀ (abs_pos.mpr (mul_ne_zero hε.ne' hv)),one_mul]
      exact hh
    apply hg.vertical (b := b) hx
    have he := poly_smul p b u v v⁻¹
    rw [h,mul_zero,inv_mul_cancel₀ hv] at he
    rwa [show p.ε*x = v⁻¹*u by unfold x; field_simp]
  have hu := (abs_pos.mp ((abs_nonneg _).trans_lt hl))
  refine ⟨hu, ?_⟩
  rw [← mul_div_assoc,abs_div,div_le_iff₀ (abs_pos.mpr hu),one_mul]
  exact hl.le

def signed (b : Bool) (s : ℝ) : ℝ := if b then s else -s

theorem Good.slope_bound {b : Bool} (hg : Good p C) {s : ℝ} (hy : |p.ε*s| ≤ 1)
    (hq : Q p (1,p.ε*s) = k • W p b (1,p.ε*s)) : |s| ≤ 12 := by
  let y := p.ε*s
  have hw : ((1:ℝ),y) ≠ (0:Point) := by simp
  have hb := hg.coarse hw (by simp) hy hq
  have he : |(W p b (1,y)).1| ≤ 2 := by
    cases b
    · simp only [W,Bool.false_eq_true,↓reduceIte,A,Prod.fst_neg,abs_neg]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos hg.eps,abs_one]
      linarith only [mul_le_of_le_one_right hg.eps.le hy,hg.small]
    · norm_num [W]
  have hf : |(Q p (1,y)).1| ≤ 3*p.ε*2 := by
    rw [hq,Prod.smul_fst,smul_eq_mul,abs_mul]
    exact mul_le_mul hb he (abs_nonneg _) (by linarith [hg.eps])
  have hd : |p.δ/p.ε*y^2| ≤ 1/2 * |y| := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul hg.d (by simpa only [sq] using mul_le_of_le_one_right (abs_nonneg y) hy)
      (sq_nonneg _) (by norm_num)
  have ht : |y| ≤ 12*p.ε := by
    have hh := abs_add_le ((Q p (1,y)).1) (p.δ/p.ε*y^2)
    simp only [Q,one_mul,sub_add_cancel] at hh hf
    linarith only [hh,hf,hd]
  rw [abs_mul,abs_of_pos hg.eps,mul_comm p.ε] at ht
  exact le_of_mul_le_mul_right ht hg.eps

theorem Good.slope_error {b : Bool} (hg : Good p C) {s : ℝ} (hy : |p.ε*s| ≤ 1)
    (hq : Q p (1,p.ε*s) = k • W p b (1,p.ε*s)) :
    |signed b s - k/p.ε| ≤ 12 * |p.δ/p.ε| + 3*p.ε := by
  have hs := hg.slope_bound hy hq
  have hw : ((1:ℝ),p.ε*s) ≠ (0:Point) := by simp
  have hk := hg.coarse hw (by simp) hy hq
  have hε := hg.eps
  have hd : |(p.δ/p.ε)*s*(p.ε*s)| ≤ 12 * |p.δ/p.ε| := by
    rw [abs_mul,abs_mul]
    apply (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hy).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hc : |k*(p.ε*s)| ≤ 3*p.ε := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hk
  have he := congrArg Prod.fst hq
  cases b
  · simp [W,Q,A] at he
    have eq : signed false s - k/p.ε = -(p.δ/p.ε*s*(p.ε*s)) - k*(p.ε*s) := by
      rw [signed,ite_eq_right (by decide)]
      field_simp at he ⊢
      linarith only [he]
    rw [eq]
    apply (abs_sub _ _).trans
    rw [abs_neg]
    exact add_le_add hd hc
  · simp [W,Q] at he
    have eq : signed true s - k/p.ε = p.δ/p.ε*s*(p.ε*s) := by
      rw [signed,ite_eq_left rfl]
      field_simp at he ⊢
      linarith only [he]
    rw [eq]
    exact hd.trans (le_add_of_nonneg_right (by positivity))

def margin (p : Params) (C : Orbit) : ℝ :=
  2*Gauge.spread C m₀ + 12 * |p.δ/p.ε| + 3*p.ε

theorem Good.root {b : Bool} (hg : Good p C) {u v : ℝ} (hne : u ≠ 0 ∨ v ≠ 0)
    (h : poly p b u v = 0) :
    u ≠ 0 ∧ poly p b 1 (v/u) = 0 ∧ |v/u| ≤ 12 ∧
      signed b (v/u) ∈ Ioo (-margin p C) (1+margin p C) := by
  obtain ⟨hu,hy⟩ := hg.finite hne h
  have hh := poly_smul p b u v u⁻¹
  rw [inv_mul_cancel₀ hu,h,mul_zero,← div_eq_inv_mul] at hh
  have hd := poly_smul p b 1 (v/u) p.ε
  rw [hh,mul_zero] at hd
  have hw : ((1:ℝ),p.ε*(v/u)) ≠ (0:Point) := by simp
  obtain ⟨k,hk⟩ := aligned hg.eps b hw hd
  have he := abs_le.mp (hg.slope_error hy hk)
  have hf := hg.fine hy hk
  refine ⟨hu,hh,hg.slope_bound hy hk,?_⟩
  unfold margin
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2]

end DH5.Pre
end
