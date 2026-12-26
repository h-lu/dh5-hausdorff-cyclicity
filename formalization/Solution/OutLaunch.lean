module

public import Solution.OutPort

/-! ### Selection of the initial vertical or constant height section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}

structure Start (l : Ultrafilter ℕ) (P : ℕ → Params) (r : ℕ → ℝ) (Ω : ℕ → Orbit)
    (M R ω : ℝ) (a : ℕ → ℝ) : Prop extends Port l P r Ω M R where
  posω : 0 < ω
  narrow : ω ≤ M⁻¹
  launch : ∀ᶠ i in l, a i < finish P r Ω M i ∧ At (P i) (r i) (Ω i) (a i) ∧
    curve P r Ω i (a i) ∈ Icc ω 3 ∧
    curve P r Ω i (a i) ≤ slant M⁻¹ (h (P i) (r i)) (a i)

theorem Port.narrow (e : Port l P r Ω M R) : M⁻¹ ≤ tiny := by
  rw [← one_div,div_le_iff₀ e.Mpos,tiny]
  linarith only [e.large]

theorem Port.slanted (e : Port l P r Ω M R) :
    ∀ᶠ i in l, ∀ t, M⁻¹ < slant M⁻¹ (h (P i) (r i)) t := by
  have he := (e.seq.lim.height.mono_left e.le).const_mul M⁻¹
  rw [mul_zero] at he
  filter_upwards [he.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with i hi t
  have hv := vp t
  have hh : 0 < 1+M⁻¹*h (P i) (r i) := by linarith only [hi]
  apply lt_of_lt_of_le (lt_add_of_pos_right M⁻¹ (mul_pos hh hv))
  exact le_mul_of_one_le_right (add_pos e.α (mul_pos hh hv)).le (le_add_of_nonneg_right hv.le)

variable (s : Core.Series l P r Ω b A H Z k) (e : Port l P r Ω M R)
include s e

theorem constant_start (h : Core.Regular b A H) {ω : ℝ} (hω : 0 < ω) (hw : ω ≤ M⁻¹) :
    ∃ a, Start l P r Ω M R ω a ∧
      (∀ᶠ i in l, curve P r Ω i (a i) = ω) ∧
      Tendsto (fun i => unit (P i) (r i)/Real.exp (a i)) l (𝓝 0) := by
  have hz := (s.lz 1).mul ((e.seq.shrink.mono_left e.le).const_add 1)
  rw [s.shape.straight h,zero_mul] at hz
  have ht : ∀ᶠ i in l, ∃ t, unit (P i) (r i) ≤ Real.exp t ∧ t < finish P r Ω M i ∧
      At (P i) (r i) (Ω i) t ∧ curve P r Ω i t = ω := by
    filter_upwards [e.over 1,s.core 1,e.endpt,e.slanted,hz.eventually_lt_const hω]
      with i hi hu hh ha hl
    let x := Real.log (unit (P i) (r i)*1)
    let y := finish P r Ω M i
    have hx : x < y := (Real.log_lt_iff_lt_exp (mul_pos hu.scale.pos one_pos)).mpr hi
    obtain ⟨h₁,h₂⟩ := overlap one_pos hu
    have hc : ContinuousOn (curve P r Ω i) (Icc x y) := fun _ h =>
      (hh.1.interval h₁ h).ode.continuousAt.continuousWithinAt
    have h₃ : curve P r Ω i x ≤ ω := by
      rw [show curve P r Ω i x = _ from h₂]
      simpa only [mul_one,one_pow,div_one] using! hl.le
    have h₄ : ω < curve P r Ω i y := (hw.trans_lt (ha y)).trans_eq hh.2.symm
    obtain ⟨t,ha',he⟩ := intermediate_value_Icc hx.le hc ⟨h₃,h₄.le⟩
    have hp : unit (P i) (r i) ≤ Real.exp t :=
      (Real.log_le_iff_le_exp hu.scale.pos).mp (by simpa only [x,mul_one] using ha'.1)
    exact ⟨t,hp,ha'.2.lt_of_ne (by rintro rfl; exact h₄.ne he.symm),hh.1.interval h₁ ha',he⟩
  obtain ⟨a,ha⟩ := select_tail ht
  refine ⟨a,⟨e,hω,hw,?_⟩,ha.mono fun _ hi => hi.2.2.2,?_⟩
  · filter_upwards [ha,e.slanted] with i hi hh
    rw [hi.2.2.2]
    exact ⟨hi.2.1,hi.2.2.1,⟨le_rfl,hw.trans (e.narrow.trans (by norm_num [tiny]))⟩,
      (hw.trans_lt (hh _)).le⟩
  let t := fun i => Real.exp (a i)/unit (P i) (r i)
  have hp : ∀ᶠ i in l, 1 ≤ t i := by
    filter_upwards [ha,s.core 1] with i hi hu
    exact (one_le_div hu.scale.pos).mpr hi.1
  rcases finite_or_infinite l t with ⟨T,hT⟩|hT
  · have h₁ := ge_of_tendsto hT hp
    have ht' := s.Z tendsto_id hT
    rw [s.shape.straight h] at ht'
    have hb := ((s.seq.shrink.mono_left s.le).mul hT).const_add 1
    have hc := (ht'.mul hb).div (hT.pow 2) (pow_pos (zero_lt_one.trans_le h₁) 2).ne'
    rw [zero_mul,zero_div] at hc
    obtain ⟨i,hi,hh,hj,he⟩ := (ha.and (hp.and
      ((s.seq.control (tendsto_id.mono_left s.le) hT).and (hc.eventually_lt_const hω)))).exists
    have hu := hj.1.scale.pos
    have h₄ := (overlap (zero_lt_one.trans_le hh) hj.1).2
    simp only [id_eq] at h₄ he hu
    simp only [Pi.div_apply,Core.curve] at he
    unfold curve at hi
    rw [← h₄,show unit (P i) (r i)*t i = Real.exp (a i) from mul_div_cancel₀ _ hu.ne',
      Real.log_exp,hi.2.2.2] at he
    exact (lt_irrefl ω he).elim
  have hh : Tendsto t l atTop := hT.congr' (hp.mono fun _ hi =>
    abs_of_pos (zero_lt_one.trans_le hi))
  exact hh.inv_tendsto_atTop.congr' (Eventually.of_forall fun i => inv_div _ _)

end DH5.Line.Outward
end
