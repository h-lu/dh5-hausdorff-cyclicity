module

public import Solution.LowCompare

/-! ### The entire lower passage exists and contracts toward the limiting graph -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {κ δ M ε R t a b x : ℝ} {q : Param} {u : ℝ → ℝ}

theorem low_control (he : 0 < ε) (hab : a ≤ b) (hR : 0 ≤ R)
    (h : ∀ t ∈ Icc a b, ∃ α r, HasDerivAt u (α*u t+r) t ∧
      α ≤ -(1/2)/(t^2+ε^2) ∧ |r| ≤ R/(t^2+ε^2)) :
    |u b| ≤ |u a| * drop ε a b+2*R := by
  have ha : |u a| ≤ |u a| * drop ε a a+2*R := by simp [drop,hR]
  refine shield (v := fun t => |u a| * drop ε a t+2*R) (g := fun _ => 0) hab ha ?_
  intro t ht
  have hp : 0 < t^2+ε^2 := by positivity
  obtain ⟨α,r,hd,hα,hr⟩ := h t ht
  refine ⟨α,r,_,0,hd,((drop_d he a t).const_mul |u a|).add_const _,hasDerivAt_const _ _,
    hα.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le),?_⟩
  have hl := mul_le_mul_of_nonneg_right hα
    (show 0 ≤ |u a| * drop ε a t+2*R by unfold drop; positivity)
  refine (add_le_add hl hr).trans_eq ?_
  ring

namespace LowZone
variable (h : L.LowZone κ δ M ε q)
include h

theorem approach (hu : L.LowPath δ q a b x u) (ht : ∀ t ∈ Icc a b, |t| ≤ δ) :
    |u b-(1+b)| ≤ |x-(1+a)| * drop ε a b+2*(M*ε^2) := by
  rw [← hu.start]
  have hp := h.positive
  apply low_control (u := fun t => u t-(1+t)) h.pos hu.order (by positivity)
  intro t hi
  obtain ⟨α,hα,he⟩ := h.secant (ht t hi) (x := 1+t) (by simpa using ht t hi) (hu.range _ hi)
  refine ⟨α,_,?_,hα.2,h.defect (ht t hi)⟩
  convert! (hu.ode hi).sub ((hasDerivAt_id' t).const_add 1) using 1
  linarith only [he]

theorem path (ht : 0 < t) (ht' : t ≤ δ/8) (hx : |x-1| ≤ δ/4) :
    ∃ u, L.LowPath δ q (-t) t x u := by
  have hh := (neg_neg_of_pos ht).trans ht
  have h₁ (s) (hs : s ∈ Icc (-t) t) : |s| ≤ δ := (abs_le.mpr hs).trans
    (by linarith only [ht',ht])
  have h₂ : |x-1| < δ := hx.trans_lt (by linarith only [h.small])
  suffices ∃ u, L.bottom.Path t (q,-t,x) u ∧ ∀ s ∈ Icc (-t) t, |u s-1| ≤ δ by
    obtain ⟨u,hu,hr⟩ := this
    exact ⟨u,hh.le,hu,hr⟩
  apply System.strip hh.le h₂ (fun s hs _ hw => h.valid (h₁ s hs) hw)
  intro s hs u hu hr
  have ha := h.approach ⟨hs.1,hu,hr⟩ (fun r hm => h₁ r ⟨hm.1,hm.2.trans hs.2⟩)
  have hb := mul_le_of_le_one_right (abs_nonneg (x-(1+ -t))) (drop_le h.pos hs.1)
  have hc : |x-(1+ -t)| ≤ δ/4+t := abs_le.mpr (by
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,ht])
  rw [abs_le] at ha
  rw [abs_lt]
  constructor <;> linarith only [hs.1,hs.2,h.small,h.fit,ha.1,ha.2,hb,hc,ht']

end LowZone

end DH5.Three.Law
end
