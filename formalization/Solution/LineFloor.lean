module

public import Solution.LineSupport

/-! ### The lower boundary as a differentiable graph -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

def low (p : Params) (c : ℝ) (Γ : Orbit) (r : ℝ) : Point := by
  classical
  exact if a : ∃ z ∈ Γ, x p c z = r ∧ 0 < dx p c z then a.choose else 0

def bottom (p : Params) (c : ℝ) (Γ : Orbit) (r : ℝ) := y p c (low p c Γ r)

variable {p : Params} {Γ : Orbit} {c r : ℝ} {z : Point}
    (gs : GSimple p c) (hc : marked (normalField p) 0 Γ)
include gs hc

theorem lower (hr : Within p c Γ r) :
    low p c Γ r ∈ Γ ∧ x p c (low p c Γ r) = r ∧ 0 < dx p c (low p c Γ r) := by
  have ha : ∃ z ∈ Γ, x p c z = r ∧ 0 < dx p c z := by
    obtain ⟨⟨u,hu,h₁⟩,v,hv,h₂⟩ := hr
    obtain ⟨γ,hγ,⟨t,ht,he⟩,hd⟩ := Lane.through hc hu hv (by norm_num : (-1:ℝ)^2 = 1)
    have hx : ∀ s, HasDerivAt (fun a => x p c (γ a)) (dx p c (γ s)) s := by
      intro s
      exact (deriv_linear (c := c) (show HasDerivAt γ ((normalField p).eval (γ s)) s
        from by simpa using (hd s).2)).1
    obtain ⟨s,hs,hb,hh⟩ := first_below
      (continuous_iff_continuousAt.mpr fun s => (hx s).neg.continuousAt)
      (b := -r) (by simpa only [Pi.neg_apply,hγ,neg_lt_neg_iff] using h₁) ht
      (by simpa only [Pi.neg_apply,he,neg_lt_neg_iff] using h₂)
    replace hb := neg_injective hb
    refine ⟨γ s,(hd s).1,hb,cross gs hc (hd s).1 (by rw [show x p c (γ s) = r from hb]; exact ⟨⟨u,hu,h₁⟩,v,hv,h₂⟩) ?_⟩
    apply left_sign (hx s) hs
    intro a h
    exact (neg_lt_neg_iff.mp (hh a h)).le.trans_eq hb.symm
  rw [low,dite_eq_left ha]
  exact ha.choose_spec

theorem bottom_eq (hz : z ∈ Γ) (hs : 0 < dx p c z) :
    bottom p c Γ (x p c z) = y p c z := by
  have ha : ∃ q ∈ Γ, x p c q = x p c z ∧ 0 < dx p c q := ⟨z,hz,rfl,hs⟩
  obtain ⟨hq,he,hp⟩ := ha.choose_spec
  have hu := support gs hc hq (Or.inl hz)
  have hv := support gs hc hz (Or.inl hq)
  rw [he,sub_self,mul_zero] at hu hv
  rw [bottom,low,dite_eq_left ha]
  exact le_antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_right hu hp))
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hv hs))

theorem bottom_hit (hr : Within p c Γ r) :
    lift p c (r,bottom p c Γ r) = low p c Γ r := by
  have h := (lower gs hc hr).2.1
  nth_rw 1 [← h]
  exact lift_project gs.2.2.2.2.ne' _

theorem bottom_deriv (hr : Within p c Γ r) :
    HasDerivAt (bottom p c Γ) (dy p c (low p c Γ r)/dx p c (low p c Γ r)) r := by
  obtain ⟨hz,he,hp⟩ := lower gs hc hr
  obtain ⟨γ,T,heq,⟨_,hd,_,hγ,_⟩⟩ := exists_isMinimalPeriodParam hc.1 _ hz
  have h0 : ∀ t, γ t ∈ Γ := fun t => hγ ▸ mem_range_self t
  have ha := fun t => deriv_linear (c := c) (hd t)
  have hb : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hv : Continuous (fun t => dx p c (γ t)) := by
    unfold dx linear Z QuadField.eval; fun_prop
  have hx := hasStrictDerivAt_of_hasDerivAt_of_continuousAt
    (Eventually.of_forall fun t => (ha t).1) (hv.continuousAt (x := 0))
  have hn : 0 < dx p c (γ 0) := heq.symm ▸ hp
  let g := HasStrictDerivAt.localInverse _ _ _ hx hn.ne'
  have h₁ : g (x p c (γ 0)) = 0 := (hx.eventually_left_inverse hn.ne').self_of_nhds
  have h₂ : HasDerivAt g _ (x p c (γ 0)) := (hx.to_localInverse hn.ne').hasDerivAt
  have h₃ := (ha (g (x p c (γ 0)))).2.comp _ h₂
  have h₄ : HasDerivAt (bottom p c Γ) (dy p c (γ 0)/dx p c (γ 0)) (x p c (γ 0)) := by
    rw [h₁] at h₃
    rw [div_eq_mul_inv]
    apply h₃.congr_of_eventuallyEq
    have ht : Tendsto g (𝓝 (x p c (γ 0))) (𝓝 0) := by simpa only [h₁] using h₂.continuousAt.tendsto
    filter_upwards [hx.eventually_right_inverse hn.ne',
      (hv.continuousAt.tendsto.comp ht).eventually_const_lt hn] with s ha' hb'
    exact (congrArg (bottom p c Γ) ha'.symm).trans (bottom_eq gs hc (h0 (g s)) hb')
  rwa [heq,he] at h₄

end DH5.Line
end
