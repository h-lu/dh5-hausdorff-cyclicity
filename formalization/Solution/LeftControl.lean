module

public import Solution.LeftLaw

/-! ### Validation of the shooting estimates on the left passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Left

open Chart Infinity Track
open Upper (pack unpack Pack)

variable {p : ℕ → Params} {C : ℕ → Orbit} {t s w : ℕ → ℝ} {x : ℕ → ℝ → ℝ}

theorem control (h : Sequence p C 0) (hw : Tendsto w atTop (𝓝 0))
    (ho : ∀ᶠ i in atTop, Outlet (p i) (C i) (t i) (w i) (s i))
    (hx : ∀ᶠ i in atTop, Arc (p i) (C i) (t i) (s i) (x i)) :
    ∀ᶠ i in atTop, Control (A (p i) (V (C i) (s i))) (B (p i)) (x i)
      (T (C i) (t i) (s i)) (Real.sqrt (w i)) := by
  have he : Tendsto (fun i => Real.sqrt (w i)) atTop (𝓝 0) := by simpa using! hw.sqrt
  apply controls (L := law) (p := fun i z => parameters (p i) (x i z))
    (w := fun i z => offset (V (C i) (s i)) z (x i z)) he
  · filter_upwards [ho,hx] with i hi hj
    refine ⟨Real.sqrt_pos.mpr hi.pos,?_⟩
    intro z hz
    rw [Real.sq_sqrt hi.pos.le]
    exact ⟨offset_bound hi hj hz,patch _ _ _ _⟩
  intro u hu hz
  let v := fun z : ℕ × ℝ => Real.exp (x z.1 z.2)
  have hr : ∀ᶠ z : ℕ × ℝ in u, |v z| ≤ 2 ∧
      |(p z.1).a₀/(v z)^2| ≤ w z.1^6 ∧ |(p z.1).a₁/v z| ≤ w z.1^6 := by
    filter_upwards [hu.eventually ho,hu.eventually hx,hz] with z hi hj hk
    have hh := (hj.data z.2 hk).1
    have hb := hh.2.trans hi.upper
    have ht := hi.size ⟨hh.1,hb.trans (by norm_num)⟩
    exact ⟨(abs_of_pos (Real.exp_pos _)).le.trans hb,ht.1,ht.2.1⟩
  obtain ⟨r,hv⟩ := finite_limit (hr.mono fun _ hi => hi.1)
  have ha := (hw.comp hu).pow 6
  rw [zero_pow (by decide)] at ha
  have h₀ := abs_bound_zero (g := fun z => (p z.1).a₀/(v z)^2) ha (hr.mono fun _ hi => hi.2.1)
  have h₁ := abs_bound_zero (g := fun z => (p z.1).a₁/v z) ha (hr.mono fun _ hi => hi.2.2)
  obtain ⟨_,h₂,hδ⟩ := h.limit (Or.inl rfl)
  have hp := (h.norm.2.1.comp hu).prodMk_nhds (h₀.prodMk_nhds (h₁.prodMk_nhds
    ((h₂.comp hu).prodMk_nhds (hδ.comp hu))))
  exact ⟨(0,r),hp.prodMk_nhds hv,smooth r⟩

variable {p : Params} {C : Orbit} {t s w : ℝ} {x : ℝ → ℝ}

theorem distance (h : Outlet p C t w s) (hx : Arc p C t s x) :
    1/2 ≤ |x (T C t s)-x 0| := by
  rw [hx.terminal,hx.initial,abs_sub_comm]
  have he : 1/2 ≤ Real.log 4 := by
    have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (4:ℝ)⁻¹)
    rw [Real.log_inv] at hb
    linarith only [hb]
  apply le_trans _ (le_abs_self _)
  have ht := Real.log_le_log (mul_pos (by norm_num) h.t_pos) h.lower
  rw [Real.log_mul (by norm_num) h.t_pos.ne'] at ht
  linarith only [he,ht]

end DH5.Left
end
