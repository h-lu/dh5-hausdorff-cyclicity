module

public import Solution.Roof

/-! ### Passage from the positive scaled vertical to the left cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane
variable {p : Params} {c M y K L : ℝ} {Γ : Orbit} {f : ℝ → ℝ}

theorem lift_vertical (hk : 1 ≤ K) (hc : Core.At p c Γ K) (hu : unit p c*K ≤ 1)
    (hr : Run p c Γ M⁻¹ (Real.log (unit p c*K)) y) (he : End p c M⁻¹ y L)
    (hf : Roof p c Γ M (sloped p c M⁻¹) y f)
    (hd : 1/2 ≤ deriv f y) (hd' : deriv f y ≤ 1+1) (hb : |bend f y| ≤ 1) :
    ∃ g, let x := Core.graph p c Γ K
      Roof p c Γ M (Core.point p c K) x g ∧
      deriv g x < 0 ∧ -deriv g x ≤ 16 ∧ |bend g x| ≤ 2*(4+allowance L M⁻¹) := by
  have hp := hc.scale.pos
  have hk' : 0 < K := zero_lt_one.trans_le hk
  let d := (1+unit p c*K)/K^2
  let x := Core.graph p c Γ K
  let z := (fun t => d*t) x
  have hdp : 0 < d := by unfold d; positivity
  have hdu : d ≤ 2 := by
    unfold d
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hu,hk]
  obtain ⟨τ,hτ,h₁,h₂,h₃,h₄⟩ := vertical hr he
  have hz : graph p c Γ (Real.log (unit p c*K)) = z := by
    rw [(overlap hk' hc).2]
    unfold z d x; ring
  rw [hz] at hτ h₁ h₂ h₃ h₄
  have hn : deriv τ z < 0 := neg_pos.mp (lt_of_lt_of_le
    (div_pos (Real.exp_pos _) (zero_lt_one.trans_le he.large)) h₂)
  obtain ⟨ht,hj,hb'⟩ := Roof.pre (show Roof p c Γ M (sloped p c M⁻¹) (τ z) f by
    rw [h₁]; exact hf) hτ hn.ne
  rw [h₁] at hj hb'
  have hs : deriv (f ∘ τ) z < 0 := hj.trans_lt (mul_neg_of_pos_of_neg (by linarith) hn)
  have hm : -deriv (f ∘ τ) z ≤ 8 := by
    rw [hj,← mul_neg]
    linarith only [mul_le_mul hd' h₃ (neg_nonneg.mpr hn.le) (by norm_num)]
  have hw : |bend (f ∘ τ) z| ≤ 4+allowance L M⁻¹ := by
    rw [hb']
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_neg hn]
    exact add_le_add (by simpa using mul_le_mul hb h₃ (by linarith) (by norm_num)) h₄
  obtain ⟨ha,ha',ha''⟩ := linear d x
  let g := (f ∘ τ) ∘ (fun t => d*t)
  have hg : C2 g x := ht.route.1.comp x ha
  have hg' : deriv g x = deriv (f ∘ τ) z * d :=
    (d_comp (f := fun t => d*t) ht.route.1 ha).trans (congrArg _ ha')
  have hgn := hg'.trans_lt (mul_neg_of_neg_of_pos hs hdp)
  refine ⟨g,⟨ht.route.reparam ha rfl hg (Eventually.of_forall (rescale hp hk'))
    (Eventually.of_forall fun _ => rfl),ht.endpoint,hgn.ne⟩,hgn,?_,?_⟩
  · rw [hg',← neg_mul]
    exact (mul_le_mul hm hdu hdp.le (by norm_num)).trans (by norm_num)
  have hgb : bend g x = bend (f ∘ τ) z * d := by
    unfold g
    rw [bend_comp (f := fun t => d*t) ht.route.1 ha hs.ne (ha'.trans_ne hdp.ne'),ha'',ha',add_zero]
  rw [hgb,abs_mul,abs_of_pos hdp,mul_comm]
  exact mul_le_mul hdu hw (abs_nonneg _) (by norm_num)

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}

theorem vertical_roof (s : Core.Series l P r Ω b A H Z k) (e : Port l P r Ω M R)
    (h : ¬ Core.Regular b A H) :
    ∀ᶠ K in atTop, ∃ B ≥ 1, ∀ᶠ i in l, ∃ g, let x := Core.graph (P i) (r i) (Ω i) K
      Roof (P i) (r i) (Ω i) M (Core.point (P i) (r i) K) x g ∧
      deriv g x < 0 ∧ -deriv g x ≤ B ∧ |bend g x| ≤ B := by
  have ht : 0 < tol M⁻¹ := by have := e.α; unfold tol; positivity
  filter_upwards [vertical_start s e h,eventually_ge_atTop 1,eventually_ge_atTop (tol M⁻¹)⁻¹]
    with K hs hk hv
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hr := hs.actual (by
    filter_upwards [s.core K] with i hi
    rw [location,Real.exp_log (mul_pos hi.scale.pos hk'),div_mul_eq_div_div,
      div_self hi.scale.pos.ne',one_div]
    exact inv_le_of_inv_le₀ ht hv)
  obtain ⟨L,_,he⟩ := e.end_control _ hr
  have hm := (s.seq.shrink.mono_left s.le).mul_const K
  rw [zero_mul] at hm
  refine ⟨max 16 (2*(4+allowance L M⁻¹)),le_max_of_le_left (by norm_num),?_⟩
  filter_upwards [hr,he,e.join one_pos,s.core K,hm.eventually_lt_const one_pos]
    with i hi hj hh hc hu
  obtain ⟨g,hg,hd,hj,hb⟩ := lift_vertical hk hc hu.le hi hj hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  exact ⟨g,hg,hd,le_max_of_le_left hj,le_max_of_le_right hb⟩

end DH5.Line.Outward
end
