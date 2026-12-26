module

public import Solution.FirstStop

/-! ### Following an actual periodic trajectory toward the central section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {p : Params} {c σ : ℝ} {Γ : Orbit}

theorem through (hc : marked (normalField p) 0 Γ) {z q : Point} (hz : z ∈ Γ) (hq : q ∈ Γ)
    (hs : σ^2 = 1) :
    ∃ γ : ℝ → Point, γ 0 = z ∧ (∃ t ≥ 0, γ t = q) ∧
      ∀ t, γ t ∈ Γ ∧ HasDerivAt γ ((-σ) • (normalField p).eval (γ t)) t := by
  obtain ⟨γ,T,h₀,⟨ht,ht',hp,rfl,_⟩⟩ := exists_isMinimalPeriodParam hc.1 z hz
  obtain ⟨b,rfl⟩ := hq
  have hper : Periodic γ T := hp
  refine ⟨fun t => γ (-σ*t),by simpa,?_,?_⟩
  · rcases sq_eq_one_iff.mp hs with he|he
    · obtain ⟨r,hr,heq⟩ := hper.exists_mem_Ioc ht b (-T)
      refine ⟨-r,neg_nonneg.mpr (by linarith only [hr.2]),?_⟩
      simpa [he] using heq.symm
    obtain ⟨r,hr,heq⟩ := hper.exists_mem_Ioc ht b 0
    exact ⟨r,hr.1.le,by simpa [he] using heq.symm⟩
  intro t
  refine ⟨mem_range_self _,?_⟩
  have hh := (ht' (-σ*t)).scomp t ((hasDerivAt_id' t).const_mul (-σ))
  simpa only [mul_one] using! hh

theorem stop (gs : GSimple p c) (hc : marked (normalField p) 0 Γ) (hs : σ^2 = 1)
    {z : Point} (hz : z ∈ Γ) {b : ℝ} (hb : |h p c| < b) (hi : b < σ*x p c z) :
    ∃ (γ : ℝ → Point) (T : ℝ), 0 < T ∧ γ 0 = z ∧ σ*x p c (γ T) = b ∧
      (∀ t ∈ Ico 0 T, b < σ*x p c (γ t)) ∧
      (∀ t, γ t ∈ Γ) ∧ ∀ t ∈ Icc 0 T, ∀ᶠ r in 𝓝 t,
      0 < σ*x p c (γ r) ∧ HasDerivAt γ
        (((σ*x p c (γ r))⁻¹ * -σ) • (normalField p).eval (γ r)) r := by
  obtain ⟨u,hu,⟨t,ht,hq⟩,hd⟩ := through hc hz (Sky.hit gs hc 0) hs
  let X := fun t => σ*x p c (u t)
  have hu' : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).2.continuousAt
  have hx : Continuous X := by unfold X x Z; fun_prop
  have h₀ : b < X 0 := by unfold X; rwa [hu]
  have he : X t < b := by
    unfold X
    rw [hq,(Sky.coordinates gs _ _).1,neg_zero,zero_mul,zero_sub]
    rcases sq_eq_one_iff.mp hs with h|h
    · rw [h,one_mul]; exact (neg_le_abs _).trans_lt hb
    rw [h,neg_one_mul,neg_neg]; exact (le_abs_self _).trans_lt hb
  obtain ⟨s,hs',hsb,hsl⟩ := first_below hx h₀ ht he
  have hb' := (abs_nonneg _).trans_lt hb
  let g := fun t => max (b/2) (X t)
  obtain ⟨τ,hτ,hτ'⟩ := positive_clock (show Continuous g from continuous_const.max hx)
    (half_pos hb') (fun t => le_max_left _ _)
  let γ := u ∘ τ.symm
  have hzero : τ.symm 0 = 0 := (τ.symm_apply_eq).mpr hτ.symm
  refine ⟨γ,τ s,hτ ▸ τ.strictMono hs',by simp [γ,hzero,hu],?_,?_,fun t => (hd _).1,?_⟩
  · simpa [γ,X] using hsb
  · intro r hr
    apply hsl
    exact ⟨hzero ▸ τ.symm.monotone hr.1,by simpa using τ.symm.strictMono hr.2⟩
  intro r hr
  have hh : b ≤ X (τ.symm r) := by
    rcases hr.2.eq_or_lt with he|he
    · rw [he,τ.symm_apply_apply]; exact hsb.ge
    exact (hsl _ ⟨hzero ▸ τ.symm.monotone hr.1,by simpa using τ.symm.strictMono he⟩).le
  filter_upwards [((hx.comp τ.symm.continuous).continuousAt (x := r)).tendsto.eventually_const_lt ((half_lt_self hb').trans_le hh)] with a ha
  have hp : 0 < X (τ.symm a) := (half_pos hb').trans ha
  have hm := HasDerivAt.of_local_left_inverse (τ.symm.continuous.continuousAt (x := a))
    (hτ' (τ.symm a)) (show g (τ.symm a) ≠ 0 from
      ((half_pos hb').trans_le (le_max_left _ _)).ne') (Eventually.of_forall τ.apply_symm_apply)
  rw [show g (τ.symm a) = X (τ.symm a) from max_eq_right (le_of_lt ha)] at hm
  refine ⟨hp,?_⟩
  simpa only [smul_smul] using! (hd (τ.symm a)).2.scomp a hm

end DH5.Line.Lane
end
