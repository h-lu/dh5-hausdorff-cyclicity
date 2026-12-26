module

public import Solution.LaunchMargins

/-! ### Changes of sign of the full shooting difference and robustness in the closed band -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k B ε c : ℝ} {S : Setup k}

def firstGap (S : Setup k) (c ε : ℝ) := S.L.gap S.J (c,ε^2,0) (S.start ε)

namespace Window
variable (h : S.Window B ε c 0) (p : S.Precise B ε)
include h p

theorem middle_sign (hg : S.firstGap c ε = -(2*S.bias ε)) :
    2*S.bias ε < S.L.gap S.J (c,ε^2,0) (S.middle ε) := by
  have h₁ := h.right_upper p.toSpaced
  rw [← mul_assoc] at h₁
  have hr := h₁.trans_lt p.loss_small
  have hl := h.left_lower p.toSpaced
  change S.gain*Real.exp (-(2*S.L.rate (-1)*S.A)/ε) ≤ _ at hl
  have hp := (Real.exp_pos (-(S.κ*Real.pi)/ε))
  have hv := (mul_pos S.gain_pos (Real.exp_pos _)).trans_le hl
  unfold change at hl hv hr
  rw [output_left,output_left] at hl hv
  rw [output_right,output_right] at hr
  have hu := S.low.lower h.low (h.incoming (p.order.1.trans p.order.2).le)
    (h.incoming p.order.2.le) (sub_pos.mp hv).le
  have hw := (mul_le_mul_of_nonneg_right hl hp.le).trans hu
  rw [mul_assoc,← Real.exp_add,show -(2*S.L.rate (-1)*S.A)/ε+ -(S.κ*Real.pi)/ε =
    -(2*S.L.rate (-1)*S.A+S.κ*Real.pi)/ε by ring] at hw
  have hh := p.gain_big.trans_le hw
  unfold firstGap Law.gap at hg
  unfold Law.gap
  linarith only [hr,hh,hg,S.bias_pos ε]

theorem last_sign (hg : S.firstGap c ε ≤ S.reserve B/4) :
    S.L.gap S.J (c,ε^2,0) (finish B ε) < -(2*S.bias ε) := by
  have hu := (S.low.out h.low (h.incoming (z := finish B ε) le_rfl)).2
  have hv := (S.low.out h.low (h.incoming (p.order.1.trans p.order.2).le)).2
  have hh := h.right_lower p.toSpaced
  change S.reserve B ≤ S.change c ε 1 (finish B ε) at hh
  rw [change,output_right,output_right] at hh
  unfold firstGap Law.gap at hg
  unfold Law.gap
  linarith only [hg,hh,(abs_le.mp hu).2,(abs_le.mp hv).1,p.output,p.size,S.reserve_pos B]

omit h p in
private theorem changes {x y u : ℝ} (hu : 0 < u) (hh : |y-x| ≤ u) :
    (x ≤ -(2*u) → y < 0) ∧ (2*u ≤ x → 0 < y) := by
  constructor <;> intro hx <;> linarith only [hu,hx,(abs_le.mp hh).1,(abs_le.mp hh).2]

omit h p in
private theorem physical {L : Law} {q : Param} {ε β c : ℝ} (he : q.1 = c)
    (hh : Two (L.X ε β q.1)) : Two (L.X ε β c) := by rwa [← he]

theorem paired (hg : S.firstGap c ε = -(2*S.bias ε)) {d β : ℝ}
    (hm : Models (c,ε^2,d) ε β) (hd : S.Window B ε c d)
    (hb : S.cost*(|d|/ε^2) ≤ S.bias ε) : Two (S.L.X ε β c) := by
  have hv := S.bias_pos ε
  have h₁ := h.middle_sign p hg
  have h₂ := h.last_sign p (by linarith only [hg,p.size,hv])
  have h₃ := (hd.stable h (p.order.1.trans p.order.2).le).trans hb
  have h₄ := (hd.stable h p.order.2.le).trans hb
  have h₅ := (hd.stable h (z := finish B ε) le_rfl).trans hb
  unfold firstGap at hg
  apply physical (q := (c,ε^2,d)) (L := S.L) rfl
  exact Law.twice (L := S.L) (J := S.J) (q := (c,ε^2,d)) (r := S.start ε) (s := finish B ε) (z := S.middle ε) hm (fun _ ht => hd.good ht.2) p.order
    ((changes hv h₃).1 hg.le) ((changes hv h₄).2 h₁.le) ((changes hv h₅).1 h₂.le)

theorem single (hg : S.firstGap c ε ∈ Ioc 0 (S.reserve B/4)) :
    ∃ C, marked (exampleField a S.L.b S.L.τ c ε) m₀ C := by
  have hm : Models (c,ε^2,0) ε 0 := ⟨h.pos,by simp,rfl,by simp [angleData]⟩
  have hs := h.last_sign p hg.2
  have hv := S.bias_pos ε
  have hi := Law.once (r := S.start ε) (s := finish B ε) hm (fun _ ht => h.good ht.2) (p.order.1.trans p.order.2)
    hg.1 (by linarith only [hs,hv])
  simpa [X] using hi

end Window

end DH5.Three.Setup
end
