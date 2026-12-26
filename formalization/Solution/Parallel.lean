module

public import Solution.PreStretch

/-!
### The two projective polynomials

For the angular cubic compare Q to w. For the parallelism cubic compare
Q to -A w. With this sign both proportionality constants satisfy the
same strict inequality against the supporting functional.
-/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Pre
variable {p : Params} {C : Orbit} {w : Point} {k : ℝ}

def W (p : Params) (b : Bool) (w : Point) := if b then w else -A p w

def poly (p : Params) (b : Bool) (u v : ℝ) := if b then homG p u v else homH p u v

theorem poly_smul (p : Params) (b : Bool) (u v r : ℝ) :
    poly p b (r*u) (r*v) = r^3 * poly p b u v := by
  cases b <;> simp only [poly,Bool.false_eq_true,↓reduceIte,homG,homH] <;> ring

theorem poly_det (hp : 0 < p.ε) (b : Bool) (w : Point) :
    poly p b (p.ε*w.1) w.2 = p.ε * det2 (W p b w) (Q p w) := by
  cases b <;> simp [poly,W,A,Q,det2,homG,homH] <;> field_simp; ring

theorem eq_smul_of_det {u v : Point} (hu : u ≠ 0) (h : det2 u v = 0) :
    ∃ k : ℝ, v = k • u := by
  unfold det2 at h
  by_cases hx : u.1 = 0
  · have hy : u.2 ≠ 0 := fun h => hu (Prod.ext hx h)
    refine ⟨v.2/u.2, ?_⟩
    ext <;> dsimp <;> field_simp; linarith only [h]
  refine ⟨v.1/u.1, ?_⟩
  ext <;> dsimp <;> field_simp; linarith only [h]

theorem aligned (hp : 0 < p.ε) (b : Bool) (hw : w ≠ 0)
    (h : poly p b (p.ε*w.1) w.2 = 0) : ∃ k : ℝ, Q p w = k • W p b w := by
  rw [poly_det hp] at h
  apply eq_smul_of_det _ ((mul_eq_zero.mp h).resolve_left hp.ne')
  cases b
  · have hd := mul_pos hp (sizeSq_pos hw)
    rw [← detA] at hd
    simp only [W,Bool.false_eq_true,↓reduceIte,neg_ne_zero]
    intro he
    simp [he,det2] at hd
  · exact hw

theorem W_neg (p : Params) (b : Bool) (w : Point) : W p b (-w) = -W p b w := by
  cases b <;> simp [W,A_neg]

theorem Good.less {b : Bool} (hg : Good p C) (hw : w ≠ 0) (hq : Q p w = k • W p b w) :
    ∃ n : Point, |n.1| ≤ Gauge.spread C m₀ ∧ -1-Gauge.spread C m₀ ≤ n.2 ∧
      n.2 ≤ Gauge.spread C m₀ ∧ k < p.ε * (n.1*w.2 - n.2*w.1) := by
  obtain ⟨n,hn,ha,hb,hc,hd⟩ := support hg.orbit hw
  refine ⟨n,ha,hb,hc,?_⟩
  have hr := (rad_hit hg.orbit.2 hw).1
  have he : form n (A p w) = rad C m₀ w - p.ε * (n.1*w.2 - n.2*w.1) := by
    rw [← hn]
    dsimp [form,A]; ring
  rw [hq,form_smul] at hd
  cases b
  · have hv := angular hg.eps hg.orbit hw
    have hq' : det2 w (Q p w) = -k * (p.ε * sizeSq w) := by
      rw [hq,← detA]
      simp [W,det2]
      ring
    rw [hq'] at hv
    have hrk : 0 < rad C m₀ w - k := by
      apply pos_of_mul_pos_right _ (mul_pos hg.eps (sizeSq_pos hw)).le
      linarith only [hv]
    have ha' : form n (A p w) = 0 := by
      change rad C m₀ w * form n (A p w) + k * form n (-A p w) = 0 at hd
      rw [form_neg] at hd
      exact (mul_eq_zero.mp (show (rad C m₀ w - k) * form n (A p w) = 0 by
        linarith only [hd])).resolve_left hrk.ne'
    linarith only [he,ha',hrk]
  · change rad C m₀ w * form n (A p w) + k * form n w = 0 at hd
    rw [hn] at hd
    have ha' : form n (A p w) + k = 0 := by
      exact (mul_eq_zero.mp (show rad C m₀ w * (form n (A p w) + k) = 0 by
        linarith only [hd])).resolve_left hr.ne'
    linarith only [he,ha',hr]

theorem neg_aligned {b : Bool} (hq : Q p w = k • W p b w) :
    Q p (-w) = (-k) • W p b (-w) := by rw [Q_neg,W_neg,hq,neg_smul,smul_neg,neg_neg]

theorem Good.coarse {b : Bool} (hg : Good p C) (hw : w ≠ 0)
    (hx : |w.1| ≤ 1) (hy : |w.2| ≤ 1) (hq : Q p w = k • W p b w) : |k| ≤ 3*p.ε := by
  have go {v : Point} {l : ℝ} (hv : v ≠ 0) (hx' : |v.1| ≤ 1) (hy' : |v.2| ≤ 1)
      (hh : Q p v = l • W p b v) : l ≤ 3*p.ε := by
    obtain ⟨n,h₁,h₂,h₃,h₄⟩ := hg.less hv hh
    have ha : |n.1*v.2| ≤ 1 := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hy').trans (h₁.trans hg.spread)
    have hb : |n.2*v.1| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx').trans
        (abs_le.mpr ⟨by linarith [hg.spread],by linarith [hg.spread]⟩)
    apply h₄.le.trans
    rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]) hg.eps.le
  have hh := go (neg_ne_zero.mpr hw) (by simpa using hx) (by simpa using hy) (neg_aligned hq)
  exact abs_le.mpr ⟨by linarith,go hw hx hy hq⟩

theorem Good.fine {b : Bool} (hg : Good p C) {y : ℝ} (hy : |y| ≤ 1)
    (hq : Q p (1,y) = k • W p b (1,y)) :
    -2*Gauge.spread C m₀ < k/p.ε ∧ k/p.ε < 1 + 2*Gauge.spread C m₀ := by
  have hw : ((1:ℝ),y) ≠ (0:Point) := by simp
  obtain ⟨n,h₁,h₂,_,hu⟩ := hg.less hw hq
  obtain ⟨m,h₃,_,h₄,hl⟩ := hg.less (neg_ne_zero.mpr hw) (neg_aligned hq)
  dsimp at hu hl
  have est (x : ℝ) (h : |x| ≤ Gauge.spread C m₀) :
      -Gauge.spread C m₀ ≤ x*y ∧ x*y ≤ Gauge.spread C m₀ := by
    rw [← abs_le,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans h
  rw [lt_div_iff₀ hg.eps, div_lt_iff₀ hg.eps]
  constructor
  · have hh := mul_le_mul_of_nonneg_right (est _ h₃).1 hg.eps.le
    linarith only [hh,hl,mul_le_mul_of_nonneg_right h₄ hg.eps.le]
  · have hh := mul_le_mul_of_nonneg_right (est _ h₁).2 hg.eps.le
    linarith only [hh,hu,mul_le_mul_of_nonneg_right h₂ hg.eps.le]

end DH5.Pre
end
