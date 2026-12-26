module

public import Solution.RadialEstimate

/-! ### Convergence of reciprocal radii, uniformly in direction -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
namespace Gauge
variable {X : QuadField} {m v : Point} {C : Orbit}

theorem horizontal (h : marked X m C) (he : X.eval m = 0) {x : ℝ} (hx : |x| = 1)
    (ht : total C m ≤ 4) : rad C m (x,0) ≤ Real.sqrt (20 * err X m (x,0)) := by
  have hv : (x,(0:ℝ)) ≠ (0:Point) := by
    intro hz
    have := congrArg Prod.fst hz
    simp [show x = 0 from this] at hx
  have hr := rad_nonneg h.2 (x,0)
  obtain ⟨n,hn,hm,_⟩ := rad_support h hv he
  have hb : rad C m (x,0) ≤ 4 := by
    rw [← hn]
    simp only [form,mul_zero,add_zero]
    apply (le_abs_self _).trans
    rw [abs_mul,hx,mul_one]
    exact (coeff_le h.2 hm).1.trans ht
  have hh := (le_abs_self _).trans (error_le h he hv)
  simp only [add_zero] at hh
  rw [← Real.sqrt_sq hr]
  apply Real.sqrt_le_sqrt
  rw [pow_two]
  have hg := err_nonneg X m (x,0)
  apply hh.trans
  have hk : total C m * (rad C m (x,0)+1) ≤ 20 := by
    nlinarith only [ht,hb,hr]
  linarith only [mul_le_mul_of_nonneg_right hk hg]

def spread (C : Orbit) (m : Point) : ℝ :=
  rad C m (1,0) + rad C m (-1,0) + rad C m (0,1) + |rad C m (0,-1)-1|

theorem spread_nonneg (hm : inside C m) : 0 ≤ spread C m :=
  add_nonneg (add_nonneg (add_nonneg (rad_nonneg hm _) (rad_nonneg hm _))
    (rad_nonneg hm _)) (abs_nonneg _)

theorem slope_bounds (hm : inside C m) {n : Point} (hn : ∀ w, form n w ≤ rad C m w) :
    |n.1| ≤ spread C m ∧ -1-spread C m ≤ n.2 ∧ n.2 ≤ spread C m := by
  have h₁ := hn (1,0)
  have h₂ := hn (-1,0)
  have h₃ := hn (0,1)
  have h₄ := hn (0,-1)
  simp [form] at h₁ h₂ h₃ h₄
  have ha := rad_nonneg hm (1,0)
  have hb := rad_nonneg hm (-1,0)
  have hc := rad_nonneg hm (0,1)
  have hd := abs_nonneg (rad C m (0,-1)-1)
  have he := le_abs_self (rad C m (0,-1)-1)
  simp only [abs_le,spread]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,ha,hb,hc,hd,he]

def limit (v : Point) : ℝ := max (-v.2) 0

theorem approx (h : marked X m C) (he : X.eval m = 0) (v : Point) :
    |rad C m v - limit v| ≤ spread C m * weight v := by
  have hs := spread_nonneg h.2
  have ht := rad_nonneg h.2 v
  have hw : 0 ≤ weight v := add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_cases hv : v = 0
  · simp [hv,limit,weight]
  obtain ⟨n,hn,hl,_⟩ := rad_support h hv he
  obtain ⟨ha,hb,hc⟩ := slope_bounds h.2 hl
  have ha' : n.1 * v.1 ≤ spread C m * |v.1| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  rw [abs_sub_le_iff]
  constructor
  · rw [← hn, form, weight, mul_add,limit]
    rcases le_total 0 v.2 with hy|hy
    · rw [max_eq_right (neg_nonpos.mpr hy),abs_of_nonneg hy,sub_zero]
      exact add_le_add ha' (mul_le_mul_of_nonneg_right hc hy)
    · rw [max_eq_left (neg_nonneg.mpr hy),abs_of_nonpos hy]
      linarith only [ha', mul_le_mul_of_nonpos_right hb hy]
  · rw [limit]
    rcases le_total 0 v.2 with hy|hy
    · rw [max_eq_right (neg_nonpos.mpr hy),zero_sub]
      exact le_trans (neg_nonpos.mpr ht) (mul_nonneg hs hw)
    obtain ⟨u,hu,hu',_⟩ := rad_support h (v := (0,-1)) (by norm_num) he
    have hu₁ := (slope_bounds h.2 hu').1
    have hu₂ : |u.2 + 1| ≤ spread C m := by
      simp only [form,mul_zero,zero_add,mul_neg,mul_one] at hu
      have he' : u.2 + 1 = -(rad C m (0,-1)-1) := by linarith
      rw [he',abs_neg,spread]
      exact le_add_of_nonneg_left (add_nonneg (add_nonneg (rad_nonneg h.2 _)
        (rad_nonneg h.2 _)) (rad_nonneg h.2 _))
    have hq := hu' v
    rw [max_eq_left (neg_nonneg.mpr hy)]
    have est : |u.1*v.1+(u.2+1)*v.2| ≤ spread C m * weight v := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,weight,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hu₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hu₂ (abs_nonneg _))
    unfold form at hq
    linarith only [hq,(abs_le.mp est).1]

/-- All constants and contacts may vary with the index. -/
theorem tends {α : Type*} {l : Filter α} {Y : α → QuadField} {z : α → Point} {D : α → Orbit}
    (hy : Tendsto Y l (𝓝 base)) (hz : Tendsto z l (𝓝 m₀))
    (hm : ∀ᶠ t in l, marked (Y t) (z t) (D t) ∧ (Y t).eval (z t) = 0) :
    Tendsto (fun t => spread (D t) (z t)) l (𝓝 0) := by
  have err₀ := err_tendsto hy hz
  have hh : ∀ᶠ t in l, total (D t) (z t) ≤ 4 ∧
      |rad (D t) (z t) (0,-1)-1| ≤ 6 * err (Y t) (z t) (0,-1) := by
    filter_upwards [hm,(err₀ (1,1)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      (err₀ (-1,1)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      (err₀ (0,-1)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with t ht ha hb hc
    exact south ht.1 ht.2 ha hb hc
  have h₁ (x : ℝ) (hx : |x| = 1) : Tendsto (fun t => rad (D t) (z t) (x,0)) l (𝓝 0) := by
    refine squeeze_zero' (hm.mono fun t ht => rad_nonneg ht.1.2 _) ?_
      (show Tendsto (fun t => Real.sqrt (20 * err (Y t) (z t) (x,0))) l (𝓝 0) from
        by simpa using ((err₀ (x,0)).const_mul 20).sqrt)
    filter_upwards [hm,hh] with t ht h
    exact horizontal ht.1 ht.2 hx h.1
  have h₂ : Tendsto (fun t => rad (D t) (z t) (0,1)) l (𝓝 0) := by
    refine squeeze_zero' (hm.mono fun t ht => rad_nonneg ht.1.2 _) ?_
      (show Tendsto (fun t => 4 * err (Y t) (z t) (0,1)) l (𝓝 0) from
        by simpa using (err₀ (0,1)).const_mul 4)
    filter_upwards [hm,hh] with t ht h
    exact (upper ht.1 ht.2 0).trans (mul_le_mul_of_nonneg_right h.1 (err_nonneg _ _ _))
  have h₃ : Tendsto (fun t => |rad (D t) (z t) (0,-1)-1|) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun t => abs_nonneg _) (hh.mono fun _ h => h.2)
      (by simpa using (err₀ (0,-1)).const_mul 6)
  simpa only [add_zero,spread] using
    (((h₁ 1 (by norm_num)).add (h₁ (-1) (by norm_num))).add h₂).add h₃

end Gauge
end DH5
end
