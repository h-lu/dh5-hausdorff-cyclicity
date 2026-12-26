module

public import Solution.PersistentSense

/-! ### Direction of the graph of fixed points over a section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

structure Sides (μ x y a b : ℝ) : Prop where
  leftUp : a < x → μ ≤ 1 → y < b
  leftDown : a < x → 1 < μ → b < y
  rightUp : x < a → 1 ≤ μ → y < b
  rightDown : x < a → μ < 1 → b < y

theorem Sides.map {μ x y a b x' y' a' b' : ℝ} (h : Sides μ x y a b)
    (hl : a' < x' → a < x) (hr : x' < a' → x < a)
    (hu : y < b → y' < b') (hd : b < y → b' < y') :
    Sides μ x' y' a' b' :=
  ⟨fun h₁ h₂ => hu (h.leftUp (hl h₁) h₂),fun h₁ h₂ => hd (h.leftDown (hl h₁) h₂),
    fun h₁ h₂ => hu (h.rightUp (hr h₁) h₂),fun h₁ h₂ => hd (h.rightDown (hr h₁) h₂)⟩

theorem Return.sides {X : QuadField} {m p : Point} {C : Orbit} {f : ℝ → ℝ}
    (hf : Return X C p (p-m) f) (hb : floquetMultiplier X C = 1 → Bent X m C) :
    ∀ᶠ s in 𝓝 (0:ℝ), Sides (floquetMultiplier X C) 0 0 s (disp f s) := by
  have hc : C2 (disp f) 0 := hf.smooth.sub contDiffAt_id
  have he : disp f 0 = 0 := by simp [disp,hf.fixed]
  have hd := d_disp hf.smooth
  rw [hf.first] at hd
  rcases lt_trichotomy (floquetMultiplier X C) 1 with hl|hl|hl
  · have hp : 0 < -deriv (disp f) 0 := by linarith
    filter_upwards [eventually_nhdsWithin_iff.mp (before_pos hc.d.neg hp),
      eventually_nhdsWithin_iff.mp (after_pos hc.d.neg hp)] with s hs ht
    refine ⟨fun h _ => ?_,fun _ h => (hl.not_ge h.le).elim,fun _ h => (hl.not_ge h).elim,fun h _ => ?_⟩
    · simpa [he] using hs h
    simpa [he] using ht h
  · filter_upwards [(hb hl).outwards hf hl] with s hs
    exact ⟨fun h _ => sub_pos.mpr (hs h.ne),fun _ h => (hl.le.not_gt h).elim,
      fun h _ => sub_pos.mpr (hs h.ne'),fun _ h => (hl.ge.not_gt h).elim⟩
  have hp : 0 < deriv (disp f) 0 := by linarith
  filter_upwards [eventually_nhdsWithin_iff.mp (before_pos hc.d hp),
    eventually_nhdsWithin_iff.mp (after_pos hc.d hp)] with s hs ht
  exact ⟨fun _ h => (hl.not_ge h).elim,fun h _ => (hs h).trans_eq he,
    fun h _ => he.symm.trans_lt (ht h),fun _ h => (hl.not_ge h.le).elim⟩

theorem implicit_decreasing {F : ℝ → ℝ → ℝ} {x y : ℝ}
    (hc : ContDiffAt ℝ 2 (uncurry F) (x,y)) (hz : F x y = 0) (hd : deriv (F x) y < 0) :
    ∃ f, f x = y ∧ C2 f x ∧ ∀ᶠ a in 𝓝 x, F a (f a) = 0 ∧
      (0 < F a y → y < f a) ∧ (F a y < 0 → f a < y) := by
  obtain ⟨f,hf,hs,he,_⟩ := implicit_scalar hc (by norm_num) hz
    (Variation.dx (hc.differentiableAt (by norm_num))).differentiableAt.hasDerivAt hd.ne
  have hv : ContinuousAt (uncurry (Variation.V F)) (x,y) :=
    (Variation.cont_V (n := 1) hc).continuousAt
  have hu : ∀ᶠ z : Point in 𝓝 (x,y), DifferentiableAt ℝ (uncurry F) z ∧
      deriv (F z.1) z.2 < 0 :=
    ((hc.eventually (by simp)).mono (fun _ h => h.differentiableAt (by norm_num))).and
      (hv.eventually (gt_mem_nhds hd))
  rw [nhds_prod_eq] at hu
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hu
  obtain ⟨b,c,hbc,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  refine ⟨f,hf,hs,?_⟩
  filter_upwards [hU,he,hs.continuousAt (isOpen_Ioo.mem_nhds (hf.symm ▸ hbc))]
    with a ha he' ht
  have hh (s) (h' : s ∈ Ioo b c) : DifferentiableAt ℝ (uncurry F) (a,s) ∧ deriv (F a) s < 0 :=
    h (show (a,s) ∈ U ×ˢ V from ⟨ha,hi h'⟩)
  have hk : StrictAntiOn (F a) (Ioo b c) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun _ h => (Variation.dx (hh _ h).1).continuousAt.continuousWithinAt)
      (fun _ h => (hh _ (interior_subset h)).2)
  exact ⟨he',fun hp => lt_of_not_ge fun h => (he'.trans_lt hp).not_ge (hk.antitoneOn ht hbc h),
    fun hp => lt_of_not_ge fun h => (hp.trans_eq he'.symm).not_ge (hk.antitoneOn hbc ht h)⟩

end DH5
end
