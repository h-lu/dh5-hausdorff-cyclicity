module

public import Solution.UpperTime

/-! ### Smooth compact family for the passage through the vertical direction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Upper

open Track

abbrev Pack := ℝ × ℝ × ℝ × ℝ × ℝ
def pack (p : Params) : Pack := (p.ε,p.a₀,p.a₁,p.a₂,p.δ)
def unpack (z : Pack) : Params := ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩

def law : Law (Pack × ℝ) := fun z r =>
  D (unpack z.1.1) (z.1.2+r) z.2 / f (unpack z.1.1) (z.1.2+r) z.2

theorem patch (p : Params) (a t x : ℝ) :
    Patch law (pack p,x) (height a t) (A p a) (B p) t x := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro s
  simp only [law,add_zero,A,height,mul_assoc,← Real.exp_add]
  rw [show -t+(t-s) = -s by ring]; rfl

theorem smooth (x : ℝ) :
    ContDiffAt ℝ 4 (uncurry law) (((0,x),0),0) ∧ ∀ r, law ((0,x),0) r = 0 := by
  constructor
  · unfold law
    apply ContDiffAt.div
    · simp only [D,Bottom.g,unpack]; fun_prop
    · simp only [f,unpack]; fun_prop
    norm_num [f,unpack]
  intro r
  simp [law,D,unpack,Bottom.g]

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {x : ℕ → ℝ → ℝ}

theorem pack_limit (h : Sequence p C 0) : Tendsto (pack ∘ p) atTop (𝓝 0) := by
  obtain ⟨h₀,h₂,hd⟩ := h.limit (Or.inl rfl)
  exact h.norm.2.1.prodMk_nhds (h₀.prodMk_nhds (h.coeff.prodMk_nhds (h₂.prodMk_nhds hd)))

theorem f_bound (h : Sequence p C 0) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-2:ℝ) 1, f (p i) s 0 ∈ Ioo (1/2:ℝ) 2 := by
  apply along_choices (P := fun _ s => s ∈ Icc (-2:ℝ) 1)
  intro u hu hz
  obtain ⟨s,hs⟩ := finite_limit (f := @Prod.snd ℕ ℝ) (K := 2)
    (hz.mono fun _ hi => abs_le.mpr ⟨hi.1,hi.2.trans (by norm_num)⟩)
  have hc : Continuous (fun z : Pack × ℝ => f (unpack z.1) z.2 0) := by
    unfold f unpack; fun_prop
  have hl := hc.continuousAt.tendsto.comp (((pack_limit h).comp hu).prodMk_nhds hs)
  rw [show f (unpack 0) s 0 = 1 by simp [f,unpack]] at hl
  exact hl.eventually (eventually_mem_set.mpr (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2)))

theorem arcs (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1))) :
    ∀ᶠ i in atTop, ∃ x, Arc (p i) (C i) (b i) x := by
  filter_upwards [f_bound h,hb.eventually_const_lt (by norm_num : (-2:ℝ) < -1),
    hb.eventually_lt_const (by norm_num : (-1:ℝ) < 1)] with i hf h₀ h₁
  apply arc (h.orbit i) h₁
  intro s hs
  have hh := (hf s ⟨h₀.le.trans hs.1,hs.2⟩).1
  have hp := mul_nonneg (sub_nonneg.mpr hs.2) (pos (h.orbit i).2 s).le
  unfold f at *
  linarith only [hp,hh]

theorem height_limit (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1))) :
    Tendsto (fun i => W (C i) (b i)) atTop (𝓝 0) := by
  have hl := hb.neg.mul (Infinity.right_limit h (hb.inv₀ (by norm_num)).neg)
  norm_num at hl
  apply hl.congr'
  filter_upwards [hb.eventually_lt_const (by norm_num : (-1:ℝ) < 0)] with i hi
  simpa using (U_eq (h.orbit i) hi).symm

def error (C : Orbit) (b : ℝ) := Real.sqrt (W C b)
def T (C : Orbit) (b : ℝ) := time C (W C b) 1

theorem err_limit (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1))) :
    Tendsto (fun i => error (C i) (b i)) atTop (𝓝 0) := by
  simpa [error] using! (height_limit h hb).sqrt

theorem control (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1)))
    (hx : ∀ᶠ i in atTop, Arc (p i) (C i) (b i) (x i)) :
    ∀ᶠ i in atTop, Control (A (p i) (W (C i) (b i))) (B (p i)) (x i)
      (T (C i) (b i)) (error (C i) (b i)) := by
  apply controls (L := law) (p := fun i t => (pack (p i),x i t))
    (w := fun i => height (W (C i) (b i))) (err_limit h hb)
  · filter_upwards with i
    have hp := pos (h.orbit i).2 (b i)
    refine ⟨Real.sqrt_pos.mpr hp,?_⟩
    intro t ht
    refine ⟨?_,patch _ _ _ _⟩
    rw [abs_of_pos (height_pos hp _),error,Real.sq_sqrt hp.le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht.1])) hp.le
  intro u hu hz
  have he := hb.eventually_const_lt (by norm_num : (-2:ℝ) < -1)
  obtain ⟨s,hs⟩ := finite_limit (f := uncurry x) (K := 2) (by
    filter_upwards [hu.eventually hx,hu.eventually he,hz] with z hi hj hk
    have hv := (hi.coord z.2 hk).1
    exact abs_le.mpr ⟨hj.le.trans hv.1,hv.2.trans (by norm_num)⟩)
  exact ⟨(0,s),((pack_limit h).comp hu).prodMk_nhds hs,smooth s⟩

end DH5.Upper
end
