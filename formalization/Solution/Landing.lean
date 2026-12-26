module

public import Solution.LaneSubexp

/-! ### Returning to the negative central vertical through the left side -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane
abbrev Left (p : Params) (c : ℝ) (Γ : Orbit) (K M : ℝ) (d : Shot) (f : ℝ → ℝ) :=
  Slide p c (-1) K Γ (slant M⁻¹ (-1*h p c)) (place p c Γ (-1) M) d f

abbrev Good (p : Params) (c : ℝ) (Γ : Orbit) :=
  h p c < 0 ∧ (floquetMultiplier (normalField p) Γ = 1 → positiveBend (normalField p) Γ)

variable {p : Params} {c K M x : ℝ} {Γ : Orbit} {d : Shot} {f g : ℝ → ℝ} {Z : ℝ → Point}
    (e : Left p c Γ K M d f)
include e

theorem landing (hr : Roof p c Γ M Z x g) :
    let y := place p c Γ (-1) M
    Route (normalField p) Z (Core.point p c (-K)) x (f ∘ g) ∧
      (f ∘ g) x = Core.graph p c Γ (-K) ∧
      deriv (f ∘ g) x = deriv f y*deriv g x ∧
      bend (f ∘ g) x = bend f y*deriv g x+bend g x := by
  have ht := e.route
  rw [neg_neg,one_smul,neg_one_mul K] at ht
  have he := e.endpoint
  rw [neg_one_mul K] at he
  have ha : Route (normalField p) (cut p c (-1) M) (Core.point p c (-K)) (g x) f := by
    rw [hr.endpoint]; exact ht
  have hn : deriv f (g x) ≠ 0 := by rw [hr.endpoint]; exact e.neg.ne
  exact ⟨ha.comp hr.route,by rw [comp_apply,hr.endpoint,he],
    by rw [d_comp ha.1 hr.route.1,hr.endpoint],
    by rw [bend_comp ha.1 hr.route.1 hn hr.nz,hr.endpoint]⟩

theorem landing_height (hc : Core.At p c Γ (-K)) (hh : 0 ≤ h p c) (hm : 0 < M)
    (hl : 0 < size p c Γ (-1) M) :
    -d.T ≤ Real.log (Core.graph p c Γ (-K)) := by
  have he : Core.graph p c Γ (-K) = d.Z/unit p c^2 := by
    simpa only [neg_one_mul] using e.floor (by simpa only [neg_one_mul] using hc)
  have ha : 1 ≤ ρ (d.r 0)*d.w 0 := by
    rw [e.η,show gate p c (-1) (slant M⁻¹ (-1*h p c)) (place p c Γ (-1) M) =
      edge p c Γ M from by simpa only [neg_neg,one_mul] using! place_eq (by norm_num : (-1:ℝ)^2 = 1) hm hl,(edge_eq e.scale.root _).2]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hi := right_mem_Icc.mpr e.arc.duration.le
  rw [Real.le_log_iff_exp_le hc.pos,he,le_div_iff₀ (pow_pos e.scale.pos _),Shot.Z,
    e.flight.height_eq hi,free]
  have hu := pow_le_pow_left₀ e.scale.pos.le e.scale.small 2
  have hp : 0 ≤ (coeff p c (-1)).h := by simpa [coeff] using hh
  linarith only [mul_nonneg hp (e.flight.feed hi).1,
    mul_le_mul_of_nonneg_right (by linarith only [hu,ha] : unit p c^2 ≤ ρ (d.r 0)*d.w 0)
      (Real.exp_pos (-d.T)).le]

theorem vertical_compare {B : ℝ} (hc : ∀ t ∈ Icc (-K) K, Core.At p c Γ t)
    (hn : 1 ≤ floquetMultiplier (normalField p) Γ)
    (hr : Roof p c Γ M (Core.point p c K) (Core.graph p c Γ K) g)
    (hg : deriv g (Core.graph p c Γ K) < 0) (hj : -deriv g (Core.graph p c Γ K) ≤ B)
    (hb : |bend g (Core.graph p c Γ K)| ≤ B) :
    let y := place p c Γ (-1) M
    let D := Core.derivative p c Γ (-K) K
    (-Real.log B ≤ logD f y + Real.log D) ∧
    (floquetMultiplier (normalField p) Γ = 1 →
      |bend f y| * B+B < -(Core.curvature p c Γ (-K) K/D) →
      positiveBend (normalField p) Γ) := by
  intro y D
  let x := Core.graph p c Γ K
  have hk := (neg_neg_of_pos e.pos).trans e.pos
  have ht := Core.effect hk hc
  have hd : 0 < D := ht.pos
  have hp : 0 < B := (neg_pos.mpr hg).trans_le hj
  obtain ⟨r,h⟩ := C2.inverse ht.route.1 ht.pos.ne'
  have hv := ht.route.inverse h
  have hv' := h.first
  have hv'' := h.second
  have hi := h.inv
  rw [ht.endpoint] at hv hv' hv'' hi
  obtain ⟨hf,he,h₁,h₂⟩ := landing e hr
  have hu : Compare (normalField p) (Core.point p c K) (Core.point p c (-K)) x (f ∘ g) r :=
    ⟨hf,hv,he.trans hi.symm,hv'.trans_ne (inv_ne_zero ht.pos.ne')⟩
  obtain ⟨hs,hx⟩ := (hc _ (right_mem_Icc.mpr hk.le)).section_flux
  obtain ⟨h₃,h₄⟩ := hu.normal rfl hs e.mark
  constructor
  · have hl := h₃ hn
    rw [h₁,hv',div_inv_eq_mul] at hl
    change 1 ≤ deriv f y * deriv g (Core.graph p c Γ K) * D at hl
    have hL : 1 ≤ (-deriv f y)*D*B := by
      linarith only [hl,mul_le_mul_of_nonneg_left hj (mul_pos (neg_pos.mpr e.neg) hd).le]
    have hl' := Real.log_le_log one_pos hL
    rw [Real.log_one,Real.log_mul (mul_pos (neg_pos.mpr e.neg) hd).ne' hp.ne',
      Real.log_mul (neg_pos.mpr e.neg).ne' hd.ne'] at hl'
    unfold logD
    linarith only [hl']
  intro hN hb'
  apply (h₄ hN).2
  apply mul_pos_of_neg_of_neg hx
  rw [sub_neg,h₂]
  have hd' : bend r x = -(Core.curvature p c Γ (-K) K / D) :=
    (eq_div_iff hd.ne').mpr hv'' |>.trans (neg_div _ _)
  rw [hd']
  apply lt_of_le_of_lt _ hb'
  apply add_le_add _ ((le_abs_self _).trans hb)
  apply (le_abs_self _).trans
  rw [abs_mul,abs_of_neg hg]
  exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)

end DH5.Line
end
