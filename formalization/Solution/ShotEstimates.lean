module

public import Solution.ShotSigns

/-! ### Secants, parameter derivatives and uniform constants on compact chart sections -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

open Line.Core
variable {a b x y M : ℝ} {f : ℝ → ℝ}

theorem slope_of_bounds (h : ∀ r ∈ uIcc x y, ∃ d ∈ Icc a b, HasDerivAt f d r) :
    ∃ d ∈ Icc a b, f y-f x = d*(y-x) := by
  have aux {x y : ℝ} (he : x < y)
      (hh : ∀ r ∈ uIcc x y, ∃ d ∈ Icc a b, HasDerivAt f d r) :
      ∃ d ∈ Icc a b, f y-f x = d*(y-x) := by
    rw [uIcc_of_le he.le] at hh
    obtain ⟨t,ht,hd⟩ := slope_point he (fun t ht =>
      (hh t ht).imp fun _ hi => hi.2)
    obtain ⟨d,hm,h'⟩ := hh t (Ioo_subset_Icc_self ht)
    exact ⟨_,hm,(div_eq_iff (sub_pos.mpr he).ne').mp (hd.unique h')⟩
  rcases lt_trichotomy x y with lt|rfl|gt
  · exact aux lt h
  · obtain ⟨d,hd,_⟩ := h x left_mem_uIcc
    exact ⟨_,hd,by simp⟩
  obtain ⟨d,hd,he⟩ := aux gt (by rwa [uIcc_comm])
  exact ⟨_,hd,by linarith only [he]⟩

theorem slope_bound (h : ∀ r ∈ uIcc x y, ∃ d, |d| ≤ M ∧ HasDerivAt f d r) :
    |f y-f x| ≤ M*|y-x| := by
  obtain ⟨d,hd,he⟩ := slope_of_bounds (a := -M) (b := M) (f := f) (x := x) (y := y)
    fun r hr => (h r hr).imp fun _ hi => ⟨abs_le.mp hi.1,hi.2⟩
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr hd) (abs_nonneg _)

theorem abs_between {z : ℝ} (hx : |x-a| ≤ M) (hy : |y-a| ≤ M) (hz : z ∈ uIcc x y) :
    |z-a| ≤ M := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add] at hx hy
  exact uIcc_subset_Icc hx hy hz

theorem abs_between_zero {z : ℝ} (hy : z ∈ uIcc 0 y) : |z| ≤ |y| := by
  simpa using abs_between (a := 0) (M := |y|) (by simp) (by simp) hy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → ℝ} {p : E} {v : ℝ}

theorem partial_d (hf : ContDiffAt ℝ 1 (uncurry F) (p,x)) :
    HasDerivAt (F p) (fderiv ℝ (uncurry F) (p,x) (0,1)) x :=
  (hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))

theorem partial_near (hf : ContDiffAt ℝ 1 (uncurry F) (p,x))
    (hd : HasDerivAt (F p) v x) (ha : a < v) (hb : v < b) :
    ∀ᶠ y in 𝓝 (p,x), ∃ d ∈ Icc a b, HasDerivAt (F y.1) d y.2 := by
  have hc := (hf.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := ((0:E),(1:ℝ))))
  rw [hd.unique (partial_d hf)] at ha hb
  filter_upwards [hf.eventually (by simp),hc.eventually_const_lt ha,hc.eventually_lt_const hb]
    with z hz hl hu
  exact ⟨_,⟨hl.le,hu.le⟩,partial_d hz⟩

theorem partial_large (hf : ContDiffAt ℝ 1 (uncurry F) (p,x)) :
    ∀ᶠ y in (atTop : Filter ℝ) ×ˢ 𝓝 (p,x), ∃ d, |d| ≤ y.1 ∧ HasDerivAt (F y.2.1) d y.2.2 := by
  let d := fderiv ℝ (uncurry F) (p,x) (0,1)
  have hh := partial_near hf (partial_d hf) (neg_lt.mpr ((neg_le_abs d).trans_lt (lt_add_one _)))
    ((le_abs_self d).trans_lt (lt_add_one _))
  filter_upwards [(eventually_ge_atTop (|d|+1)).prod_mk hh] with y hy
  obtain ⟨hM,r,hr,hd⟩ := hy
  exact ⟨_,(abs_le.mpr hr).trans hM,hd⟩

end DH5.Three
end
