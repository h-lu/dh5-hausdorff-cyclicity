module

public import Solution.LeftControl

/-! ### Physical left passage and its projected endpoint -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Left

open Chart Infinity Track

def l (d : Shot) := Real.exp d.pos
def flight (C : Orbit) (s : ℝ) (d : Shot) := d.map (V C s)

structure Passage (p : Params) (C : Orbit) (t w s : ℝ) (d : Shot) : Prop where
  outlet : Outlet p C t w s
  small : Real.sqrt w ≤ 1/2097152
  arc : Arc p C t s d.x
  transit : Transit d.x (B p) (deriv (B p)) (T C t s) (Real.sqrt w) d.y d.τ
  route : Route ((-1:ℝ) • normalField p) (start (V C s)) (LogSlope.point t)
    (Real.log s) (flight C s d)
  end_eq : flight C s d (Real.log s) = LogSlope.value C t

variable {p : Params} {C : Orbit} {t s w : ℝ} {x : ℝ → ℝ} {d : Shot}

theorem passage (h : Outlet p C t w s) (hx : Arc p C t s x) (hs : Real.sqrt w ≤ 1/2097152)
    (hc : Control (A p (V C s)) (B p) x (T C t s) (Real.sqrt w)) :
    ∃ d, Passage p C t w s d := by
  have hv := pos_V h.orbit.2 s
  have hp (z) (hz : z ∈ Icc 0 (T C t s)) : (z,x z) ∈ domain p (V C s) ∧
      0 < σ p (V C s) z (x z) ∧ HasDerivAt x (A p (V C s) z (x z)) z :=
    ⟨(hx.data _ hz).2.1,div_pos (Upper.height_pos hv _) (hx.data _ hz).2.1,(hx.data _ hz).2.2.2⟩
  obtain ⟨y,τ,hy,hr⟩ := hc.result (frame p hv) (regular _ _) hx.duration (Real.sqrt_pos.mpr h.pos)
    hs (distance h hx) hp (hx.data _ (right_mem_Icc.mpr hx.duration.le)).2.2.1.2.ne
  let d : Shot := ⟨x,y,τ⟩
  refine ⟨d,h,hs,hx,hy,?_,?_⟩
  · apply hr.reparam (g := id) contDiffAt_id hx.initial.symm
    · have hj := hy.smooth
      rw [hx.initial] at hj
      exact (d.jet _ hj).1
    · exact Eventually.of_forall fun z => by simp [start,Z,Upper.height]
    exact Eventually.of_forall fun z => by
      simp only [Z,Upper.height,LogSlope.point,flight,Shot.map,d,hx.terminal,Real.exp_log h.t_pos,
        id,sub_eq_add_neg,Real.exp_add,Real.exp_log hv]
  change Real.log (V C s)-τ (Real.log s) = _
  have he := hy.end_eq
  rw [hx.initial] at he
  rw [he,T,LogSlope.value]; ring

theorem passages {p : ℕ → Params} {C : ℕ → Orbit} {t w s : ℕ → ℝ}
    (h : Sequence p C 0) (hw : Tendsto w atTop (𝓝 0))
    (ho : ∀ᶠ i in atTop, Outlet (p i) (C i) (t i) (w i) (s i)) :
    ∃ d : ℕ → Shot, ∀ᶠ i in atTop, Passage (p i) (C i) (t i) (w i) (s i) (d i) := by
  obtain ⟨x,hx⟩ := select_tail (ho.mono fun _ hi => arc hi)
  apply select_tail
  filter_upwards [control h hw ho hx,ho,hx,
    hw.sqrt.eventually_lt_const (by norm_num : Real.sqrt 0 < 1/2097152)] with i hc hi hj hk
  exact passage hi hj hk.le hc

namespace Passage
variable (h : Passage p C t w s d)
include h

theorem near : |d.pos-Real.log s| ≤ 16*Real.sqrt w := by
  have ht := h.transit.near 0 (left_mem_Icc.mpr h.transit.time.le)
  simpa [Track.decay,h.arc.initial,Shot.pos] using ht

theorem location : s/2 ≤ l d ∧ l d ≤ 2*s := by
  have hs := h.outlet.s_pos
  have he := h.near.trans (by linarith only [h.small] : 16*Real.sqrt w ≤ 1/2)
  have ht {r : ℝ} (hr : |r| ≤ 1/2) : Real.exp r ≤ 2 := by
    have hh := Real.abs_exp_sub_one_le (hr.trans (by norm_num))
    linarith only [(abs_le.mp hh).2,hr]
  have h₁ := ht he
  have h₂ := ht (show |Real.log s-d.pos| ≤ 1/2 from (abs_sub_comm _ _).le.trans he)
  rw [Real.exp_sub,Real.exp_log hs,div_le_iff₀ hs] at h₁
  rw [Real.exp_sub,Real.exp_log hs,div_le_iff₀ (Real.exp_pos _)] at h₂
  exact ⟨by unfold l; linarith only [h₂],h₁⟩

end Passage

end DH5.Left
end
