module

public import Solution.Trials

/-! ### Negligible terms in the normalized comparison -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide.Trial

open Infinity Chart
variable {l : Filter ℕ} {p : ℕ → Params} {c : ℕ → ℝ} {C : ℕ → Orbit}
    {u : ℕ → Cuts} {z m f g : ℕ → ℝ → ℝ} {s : ℝ} (h : Trial l p c C u z m f g s)
include h

theorem rd : Tendsto (fun i => (p i).δ) l (𝓝 0) :=
  (h.seq.limit (Or.inl rfl)).2.2.mono_left h.le

theorem rp : Tendsto (fun i => P (p i) (u i).r) l (𝓝 1) := by
  simpa [P] using! h.right.sub (h.rd.mul (h.right.pow 2))

theorem lp : Tendsto (fun i => P (p i) (u i).l) l (𝓝 s) := by
  simpa [P] using! h.left.sub (h.rd.mul (h.left.pow 2))

theorem terminal : Relative l (gap p c C u)
    (fun i => ((u i).r+G (p i) (u i).r/P (p i) (u i).r)/c i) := by
  have ht := (h.short.add (h.poly.div h.rp one_ne_zero)).div h.line one_ne_zero
  rw [zero_div,add_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [h.sharp] with i hi
  simp only [Pi.div_apply]
  have hc := hi.ref.pos
  have hp := hi.P_r
  have hd : 0 < gap p c C u i := hi.delta_pos
  field_simp
  ring

theorem middle : Relative l (gap p c C u)
    (fun i => bridge (p i) (C i) (u i)) := by
  have ht := ((Center.limits h.seq h.data.data.cubic h.data.data.bounds).2.2.1.mono_left
    h.le).mul h.poly
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [h.sharp] with i hi
  change (bridge (p i) (C i) (u i)-1)/G (p i) (u i).r *
    (G (p i) (u i).r/gap p c C u i) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ hi.joins.sharp.ne']

theorem bottom : Relative l (gap p c C u)
    (fun i => rate (p i) (C i)/ρ (p i) (c i) (C i)) := by
  have ht := ((Bottom.size_zero h.seq).mono_left h.le).const_mul (96*(2/Bottom.a^2))
  rw [mul_zero] at ht
  exact Relative.logarithm h.distances ht (h.sharp.mono fun _ hi => div_pos hi.rate_pos hi.ρ_pos)
    (h.sharp.mono fun _ hi => hi.distortion)

theorem regular : Relative l (gap p c C u)
    (fun i => kR (p i) (c i) (C i) (u i)/fR (p i) (C i) (u i)) := by
  have ht : Tendsto (fun i => a (C i) (u i)) l (𝓝 0) :=
    h.data.data.right.height.mono_left h.le
  have hh := (ht.pow 2).const_mul 2000000000
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  exact Relative.logarithm h.distances hh (Eventually.of_forall fun _ =>
    div_pos (Real.exp_pos _) (Real.exp_pos _)) (h.sharp.mono fun _ hi => hi.distortion_right)

theorem entry : Relative l (gap p c C u)
    (fun i => inRate (p i) (c i) (C i) (u i) (f i)) := by
  have ht := ((width_lim h.data).mono_left h.le).const_mul 1088
  rw [mul_zero] at ht
  apply Relative.estimate h.distances ht
  filter_upwards [h.sharp] with i hi
  have hw := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hi.in_bound) hi.e_pos
  apply hi.in_bound.trans (mul_le_mul_of_nonneg_left _ hw)
  unfold gap
  linarith only [hi.short_e,hi.delta_pos,
    mul_le_mul_of_nonneg_right hi.joins.outlet.small hi.delta_pos.le]

theorem exit : Relative l (gap p c C u)
    (fun i => outRate (p i) (c i) (C i) (u i) (g i)) := by
  have ht := ((size_lim h.data).mono_left h.le).const_mul 2176
  rw [mul_zero] at ht
  apply Relative.estimate h.distances ht
  filter_upwards [h.sharp] with i hi
  have hw := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hi.out_bound) (sub_pos.mpr hi.lt)
  unfold gap
  linarith only [hi.out_bound,mul_le_mul_of_nonneg_left hi.shift.2 hw]

theorem negligible : Relative l (gap p c C u)
    (fun i => correction (p i) (c i) (C i) (u i) (f i) (g i)) :=
  ((h.bottom.mul h.regular h.distances).mul
    (h.exit.div (h.entry.mul h.middle h.distances) h.distances) h.distances).mul
    h.terminal h.distances

end DH5.Guide.Trial
end
