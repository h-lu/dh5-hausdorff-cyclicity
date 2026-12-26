module

public import Solution.Loops
public import Solution.Chart

/-! ### Comparing forward and backward passages on the actual closed orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def flux (X : QuadField) (A : ℝ → Point) (x : ℝ) := det2 (deriv A x) (X.eval (A x))

structure Section (X : QuadField) (C : Orbit) (A : ℝ → Point) (x : ℝ) : Prop where
  mem : A x ∈ C
  smooth : ContDiffAt ℝ 2 A x
  trans : flux X A x ≠ 0

structure Compare (X : QuadField) (A B : ℝ → Point) (x : ℝ) (f g : ℝ → ℝ) : Prop where
  front : Route X A B x f
  rear : Route ((-1:ℝ) • X) A B x g
  meet : f x = g x
  ne : deriv g x ≠ 0

variable {X : QuadField} {C : Orbit} {A B : ℝ → Point} {x : ℝ} {f g : ℝ → ℝ}

theorem Section.ne (h : Section X C A x) : det2 (X.eval (A x)) (deriv A x) ≠ 0 := by
  convert! neg_ne_zero.mpr h.trans using 2
  unfold flux det2; ring

theorem Section.jets (ha : Section X C A x) (hc : marked X 0 C)
    (hang : ∀ p ∈ C, 0 < det2 p (X.eval p)) (hf : Route X A A x f) (he : f x = x) :
    (1 ≤ floquetMultiplier X C → 1 ≤ deriv f x) ∧
    (floquetMultiplier X C = 1 → deriv f x = 1 ∧
      (0 < flux X A x * dd f x → positiveBend X C)) := by
  have aux (p) (hp : p ∈ C) :
      ∃ P, Return X C p p P ∧ (1 ≤ floquetMultiplier X C → 1 ≤ deriv f x) ∧
      (floquetMultiplier X C = 1 → deriv f x = 1 ∧
        (0 < flux X A x * dd f x → 0 < dd P 0)) := by
    have hs : det2 (X.eval p) p < 0 := by
      unfold det2; linarith only [show 0 < p.1*(X.eval p).2 - p.2*(X.eval p).1 from hang p hp]
    obtain ⟨γ,T,h₀,hm⟩ := exists_isMinimalPeriodParam hc.1 p hp
    obtain ⟨P,τ,r,hr⟩ := exists_isFirstReturnMap h₀ hm hs.ne
    have hR : Return X C p p P := ⟨T,τ,r,hr⟩
    obtain ⟨u,v,h⟩ := connections hc.1 hp ha.mem ha.smooth hs.ne ha.ne
    refine ⟨P,hR,h.nonattracting hf he hR,fun hj =>
      ⟨h.neutral hf he hR hj,fun hy => h.sign hf he hR hj ?_⟩⟩
    obtain ⟨k,hk,hk'⟩ := h.factor
    have h₁ : det2 (X.eval (A x)) (deriv A x) = -flux X A x := by unfold flux det2; ring
    apply pos_of_mul_pos_right (a := -det2 (X.eval p) p) _ (neg_pos.mpr hs).le
    rw [show -det2 (X.eval p) p * (deriv u x * dd f x) =
        -(deriv u x * det2 (X.eval p) p) * dd f x by ring,hk',h₁,mul_neg,neg_neg,mul_assoc]
    exact mul_pos hk hy
  obtain ⟨_,_,h₁,h₂⟩ := aux _ ha.mem
  refine ⟨h₁,fun hh => ⟨(h₂ hh).1,fun hs p hp => ?_⟩⟩
  obtain ⟨P,hP,_,hb⟩ := aux p hp
  have hdd := (hb hh).2 hs
  rw [← dd_disp hP.smooth] at hdd
  obtain ⟨T,τ,r,hr⟩ := hP
  exact ⟨T,P,τ,r,hr,hdd⟩

namespace Compare
variable (h : Compare X A B x f g)
include h

theorem closed : ∃ u, Route X A A x u ∧ u x = x ∧ deriv u x = deriv f x / deriv g x ∧
    (deriv u x = 1 → dd u x = bend f x - bend g x) := by
  obtain ⟨v,hv⟩ := h.rear.1.inverse h.ne
  have hr := h.rear.inverse hv
  rw [smul_smul,neg_mul_neg,one_mul,one_smul,← h.meet] at hr
  refine ⟨v ∘ f,hr.comp h.front,by rw [comp_apply,h.meet,hv.inv],?_,?_⟩
  · rw [d_comp hr.1 h.front.1,h.meet,hv.first,div_eq_mul_inv,mul_comm]
  intro hd
  have he : deriv f x = deriv g x := by
    rw [d_comp hr.1 h.front.1,h.meet,hv.first,inv_mul_eq_one₀ h.ne] at hd
    exact hd.symm
  have hn : deriv v (f x) ≠ 0 := by rw [h.meet,hv.first]; exact inv_ne_zero h.ne
  have hb := bend_comp hr.1 h.front.1 hn (he.trans_ne h.ne)
  rwa [bend,hd,div_one,h.meet,he,hv.second,neg_add_eq_sub] at hb

theorem test (ha : Section X C A x) (hc : marked X 0 C)
    (hang : ∀ p ∈ C, 0 < det2 p (X.eval p)) :
    (1 ≤ floquetMultiplier X C → 1 ≤ deriv f x / deriv g x) ∧
    (floquetMultiplier X C = 1 → deriv f x = deriv g x ∧
      (0 < flux X A x * (bend f x - bend g x) → positiveBend X C)) := by
  obtain ⟨u,hu,he,hd,hdd⟩ := h.closed
  obtain ⟨hi,hj⟩ := ha.jets hc hang hu he
  refine ⟨fun hh => hd ▸ hi hh,fun hh => ?_⟩
  obtain ⟨h₁,h₂⟩ := hj hh
  exact ⟨(div_eq_one_iff_eq h.ne).mp (hd.symm.trans h₁),hdd h₁ ▸ h₂⟩

theorem normal {p : Params} (he : X = normalField p) (ha : Section X C A x) (hc : marked X 0 C) :
    (1 ≤ floquetMultiplier X C → 1 ≤ deriv f x / deriv g x) ∧
    (floquetMultiplier X C = 1 → deriv f x = deriv g x ∧
      (0 < flux X A x * (bend f x - bend g x) → positiveBend X C)) := by
  subst X
  exact h.test ha hc (fun _ hv =>
    marked_rotation_zero hc (Chart.zero p) one_pos (Or.inl hv) (fun he => hc.2.1 (he ▸ hv)))

end Compare
end DH5
end
