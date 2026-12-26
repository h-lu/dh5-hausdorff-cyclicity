module

public import Solution.LaneCollect

/-! ### Projected flights on a common time and abscissa scale -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

structure Complete (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (z k : ℝ → ℝ) (K M B : ℝ) (j : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (d t : ℕ → Shot)
    (f g u : ℕ → ℝ → ℝ) (y Y : ℕ → ℝ → ℝ) (D E : ℕ → ℝ) : Prop
    extends Pair l p c Γ z k K M B j x d t f g u where
  small : M⁻¹ ≤ cap
  neg : ∀ᶠ i in l, Estimate (cfg p c (-1) i) (scale p c i) K M⁻¹ (d i) (f i)
    (left p c Γ M i) (y i) (D i)
  pos : ∀ᶠ i in l, Estimate (cfg p c 1 i) (scale p c i) K M⁻¹ (t i) (g i) (x i) (Y i) (E i)

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}
    {y Y : ℕ → ℝ → ℝ} {D E : ℕ → ℝ}

theorem Pair.complete (e : Pair l p c Γ z k K M B j x d t f g u) (hw : M⁻¹ ≤ cap)
    (ht : ∀ᶠ i in l, Tilt (j i) (x i) M⁻¹) :
    ∃ y Y D E, Complete l p c Γ z k K M B j x d t f g u y Y D E := by
  have h₁ := tilt_far e.seq e.le (by norm_num : (-1:ℝ)^2 = 1) e.wp hw
    ((e.seq.enormous (by linarith only [e.large] : 4 ≤ M)).mono_left e.le)
  have h₂ := e.L.estimates e.toSeries (by norm_num) hw e.unit_j
    (e.forcing.mono fun _ h => h.1) h₁
  have h₃ := e.R.estimates e.toSeries (by norm_num) hw e.unit_j
    (e.forcing.mono fun _ h => h.2) ht
  obtain ⟨y,hy⟩ := select_tail h₂
  obtain ⟨Y,hY⟩ := select_tail h₃
  obtain ⟨D,hD⟩ := select_tail hy
  obtain ⟨E,hE⟩ := select_tail hY
  exact ⟨y,Y,D,E,e,hw,hD,hE⟩

namespace Complete
variable (e : Complete l p c Γ z k K M B j x d t f g u y Y D E)
include e

theorem projected_gap : Tendsto (fun i => y i 0-Y i 0) l atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [e.neg,e.pos,e.gap.eventually (eventually_ge_atTop (a+960*M⁻¹))]
    with i hi hj hk
  change a+960*M⁻¹ ≤ left p c Γ M i-x i at hk
  linarith only [hk,(abs_le.mp hi.start).1,(abs_le.mp hj.start).2]

theorem ratio : Tendsto (fun i => Real.exp (y i 0-Y i 0)) l atTop :=
  Real.tendsto_exp_atTop.comp e.projected_gap

theorem right_end : Tendsto (fun i => scale p c i*v (Y i 0)) l (𝓝 0) := by
  have h₀ := e.R.long.start.const_mul 2
  rw [mul_zero] at h₀
  apply abs_bound_zero h₀
  filter_upwards [e.pos] with i hi
  have hp := hi.sh.basic.pos
  rw [abs_of_pos (mul_pos hp (vp _))]
  change _ ≤ 2*(scale p c i*v ((t i).r 0))
  have h₁ := (local_v (hi.sh.near (left_mem_Icc.mpr hi.sh.duration.le))).1
  exact (mul_le_mul_of_nonneg_left h₁ hp.le).trans_eq (by ring)

theorem velocity_left : Tendsto D l (𝓝 0) := by
  have h := (((e.seq.lim.quad.mono_left e.le).abs.const_mul 2).add
    (e.L.offset_zero.const_mul 4))
  rw [abs_zero,mul_zero,mul_zero,add_zero] at h
  exact squeeze_zero' (e.neg.mono fun _ h => h.dpos.le) (e.neg.mono fun _ h => h.upper) h

theorem velocity_right : Tendsto E l (𝓝 0) := by
  have h := (((e.seq.lim.quad.mono_left e.le).abs.const_mul 2).add
    (e.R.offset_zero.const_mul 4))
  rw [abs_zero,mul_zero,mul_zero,add_zero] at h
  exact squeeze_zero' (e.pos.mono fun _ h => h.dpos.le) (e.pos.mono fun _ h => h.upper) h

end Complete

end DH5.Line.Regular
end
