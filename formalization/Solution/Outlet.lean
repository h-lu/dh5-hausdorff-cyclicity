module

public import Solution.Reserve

/-! ### An outgoing parabolic section in the range of small relative coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Track

structure Room (p : Params) (t w : ℝ) : Prop where
  field : Shallow p
  pos : 0 < w
  small : w ≤ 1/1024
  t_pos : 0 < t
  scale : μ p/t ≤ w^6
  tail : |p.a₂| + p.δ*64 ≤ w^6

structure Outlet (p : Params) (C : Orbit) (t w s : ℝ) : Prop extends Room p t w where
  orbit : marked (normalField p) 0 C
  lower : 4*t ≤ s
  upper : s ≤ 2
  hit : V C s = w*s^2

variable {p : ℕ → Params} {C : ℕ → Orbit} {b t : ℕ → ℝ}
  {d : ℕ → Shot} {z : ℕ → ℝ → ℝ}

theorem IncomingData.outlet_floor (h : IncomingData p C b t d z)
    (hr : ∀ᶠ i in atTop, 4*t i < 1 ∧ V (C i) (4*t i) ≤ μ (p i)^8) :
    ∃ w s : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, Bottom.factor (p i) ≤ w i ∧ Outlet (p i) (C i) (t i) (w i) (s i) := by
  obtain ⟨_,ha,hδ⟩ := h.bad.limit (Or.inl rfl)
  have ht := ha.abs.add (hδ.mul_const 64)
  norm_num at ht
  have hm := (mu_limit h.bad.toSequence).pow 6
  norm_num at hm
  let P := fun i (w : ℝ) => μ (p i)/t i ≤ w^6 ∧ |(p i).a₂|+(p i).δ*64 ≤ w^6 ∧ μ (p i)^6 ≤ w ∧
    Bottom.factor (p i) ≤ w
  have hp (w) (hw : 0 < w) : ∀ᶠ i in atTop, P i w := by
    filter_upwards [h.ratio.eventually_lt_const (pow_pos hw 6),
      ht.eventually_lt_const (pow_pos hw 6),hm.eventually_lt_const hw,
      (Bottom.factor_zero h.bad.toSequence).eventually_lt_const hw] with i hi hj hk hl
    exact ⟨hi.le,hj.le,hk.le,hl.le⟩
  obtain ⟨w,hw,hv⟩ := shrinking_choice hp
  have hh : ∀ᶠ i in atTop, ∃ s, Outlet (p i) (C i) (t i) (w i) s := by
    filter_upwards [v_two h.bad.toSequence,hr,shallow h.bad.toSequence,hv,
      hw.eventually_lt_const (by norm_num : (0:ℝ) < 1/1024),h.bounds] with i hV hi hj hk hl hu
    have hw' := hk.1
    obtain ⟨ha,hb,hc,_⟩ := hk.2
    have h₁ : μ (p i) ≤ 4*t i := by
      have hd := ha.trans (pow_le_one₀ hw'.le (hl.le.trans (by norm_num)))
      rw [div_le_iff₀ hu.pos,one_mul] at hd
      linarith only [hd,hu.pos]
    have h₂ : V (C i) (4*t i) ≤ w i*(4*t i)^2 := by
      apply hi.2.trans
      rw [show (8:ℕ) = 6+2 by rfl,pow_add]
      exact mul_le_mul hc (pow_le_pow_left₀ hj.scale.le h₁ _) (by positivity) hw'.le
    have h₃ : w i*2^2 ≤ V (C i) 2 := by linarith only [hl,hV]
    have hv' := (lower (h.bad.orbit i)).continuous
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc (f := fun s => V (C i) s - w i*s^2)
      (show 4*t i ≤ 2 by linarith only [hi.1]) (by fun_prop)
      (show 0 ∈ Icc (V (C i) (4*t i) - w i*(4*t i)^2) (V (C i) 2 - w i*2^2) from
        ⟨sub_nonpos.mpr h₂,sub_nonneg.mpr h₃⟩)
    exact ⟨s,⟨hj,hw',hl.le,hu.pos,ha,hb⟩,h.bad.orbit i,hs.1,hs.2,sub_eq_zero.mp he⟩
  obtain ⟨s,hs⟩ := select_tail hh
  exact ⟨w,s,hw,(hv.and hs).mono fun _ hi => ⟨hi.1.2.2.2.2,hi.2⟩⟩

theorem IncomingData.outlet (h : IncomingData p C b t d z)
    (hr : ∀ᶠ i in atTop, 4*t i < 1 ∧ V (C i) (4*t i) ≤ μ (p i)^8) :
    ∃ w s : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, Outlet (p i) (C i) (t i) (w i) (s i) := by
  obtain ⟨w,s,hw,hs⟩ := h.outlet_floor hr
  exact ⟨w,s,hw,hs.mono fun _ hi => hi.2⟩

end DH5.Infinity
end
