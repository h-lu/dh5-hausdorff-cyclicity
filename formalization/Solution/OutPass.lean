module

public import Solution.OutJump

/-! ### Passages from the two possible starting sections on the right -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane Scalar

def sloped (p : Params) (c ω t : ℝ) := point p c 1 t (slant ω (h p c) t)
def base (p : Params) (c ω t : ℝ) := point p c 1 t ω
def gain (p : Params) (c : ℝ) (Γ : Orbit) (a b : ℝ) := amplitude (first p c Γ) a b
def shift (p : Params) (c : ℝ) (Γ : Orbit) (a b : ℝ) :=
  distortion (first p c Γ) (second p c Γ) a b

namespace Run
variable {p : Params} {c ω a b r : ℝ} {Γ : Orbit} (e : Run p c Γ ω a b)
include e

theorem end_hit (h : r ∈ Ico a b) (hn : 0 < jump p c ω b) :
    ∃ τ, Hit (normalField p) (point p c 1) r b (graph p c Γ) (slant ω (DH5.h p c))
      (first p c Γ) (second p c Γ) (jump p c ω b) (error p c ω b) τ := by
  have hr : ∀ t ∈ uIcc r b, t ∈ Icc a b := by
    rw [uIcc_of_le h.2.le]; exact fun _ ht => ⟨h.1.trans ht.1,ht.2⟩
  have hv := (e.stage _ (right_mem_Icc.mpr e.span.le)).speed
  rw [e.endpt] at hv
  exact slanted (frame e.gs) (regular _) (a := r) (b := b)
    (G := G (coeff p c 1)) (H := G₂ (coeff p c 1))
    (u := graph p c Γ) (fun t ht => e.trace _ (hr _ ht))
    (fun t ht => mul_pos (sub_pos.mpr h.2) (e.rate_pos (hr _ ht)))
    (fun t ht => e.one (hr _ ht)) (fun t ht => e.two (hr _ ht))
    (slant_smooth _ _) (slope_smooth _ _) (slant_d _ _) e.endpt
    (total_d hv (slant_d _ _ _) (slope_d _ _ _)) hn.ne'

theorem begin_hit (hr : r ∈ Ioc a b) (ha : graph p c Γ a = ω) :
    ∃ τ, Hit ((-1:ℝ) • normalField p) (point p c 1) r a (graph p c Γ) (fun _ => ω)
      (first p c Γ) (second p c Γ) (F (coeff p c 1) a ω)
        (correction (coeff p c 1) a ω 0 0) τ := by
  have hh : ∀ t ∈ uIcc r a, t ∈ Icc a b := by
    rw [uIcc_of_ge hr.1.le]; exact fun _ ht => ⟨ht.1,ht.2.trans hr.2⟩
  have hv := e.band _ (left_mem_Icc.mpr e.span.le)
  rw [ha] at hv
  have hn : F (coeff p c 1) a ω-0 ≠ 0 := by
    rw [sub_zero]; exact (lt_of_lt_of_le (by norm_num) (hv.launch rfl).1).ne'
  obtain ⟨τ,hτ⟩ := slanted (reverse (frame e.gs)) (regular _) (a := r) (b := a)
    (G := G (coeff p c 1)) (H := G₂ (coeff p c 1))
    (u := graph p c Γ) (J := fun _ => ω) (J₁ := fun _ => 0)
    (fun t ht => e.trace _ (hh _ ht))
    (fun t ht => mul_pos_of_neg_of_neg (sub_neg.mpr hr.1) (neg_neg_of_pos (e.rate_pos (hh _ ht))))
    (fun t ht => e.one (hh _ ht)) (fun t ht => e.two (hh _ ht))
    contDiff_const contDiff_const (fun t => hasDerivAt_const _ _) ha
    (total_d hv.speed (hasDerivAt_const _ _) (hasDerivAt_const _ _)) hn
  rw [sub_zero] at hτ
  refine ⟨τ,?_⟩
  unfold correction
  rw [sub_zero (F _ _ _)]
  exact hτ

theorem vertical (hn : 0 < jump p c ω b) :
    ∃ τ, Link (normalField p) (point p c 1 a) (sloped p c ω) (graph p c Γ a) b τ
      (-gain p c Γ a b/jump p c ω b)
      (shift p c Γ a b+error p c ω b*(-gain p c Γ a b/jump p c ω b)) := by
  obtain ⟨τ,hτ⟩ := e.end_hit ⟨le_rfl,e.span⟩ hn
  have hh := (eq_div_iff hn.ne').mpr hτ.first
  exact ⟨τ,hτ.route,hτ.endpoint,hh,hτ.second.trans (by rw [hh]; rfl)⟩

theorem constant (ha : graph p c Γ a = ω) (hn : 0 < jump p c ω b) :
    let L := F (coeff p c 1) a ω
    let D := L * gain p c Γ a b/jump p c ω b
    ∃ τ, Link (normalField p) (base p c ω) (sloped p c ω) a b τ D
      (error p c ω b*D-correction (coeff p c 1) a ω 0 0-L*shift p c Γ a b) := by
  obtain ⟨r,h₁,h₂⟩ := exists_between e.span
  obtain ⟨_,h₃⟩ := e.begin_hit ⟨h₁,h₂.le⟩ ha
  obtain ⟨_,h₄⟩ := e.end_hit ⟨h₁.le,h₂⟩ hn
  have hh := e.cont
  rw [uIcc_of_le e.span.le] at hh
  exact link h₁.le h₂.le hh.1 hh.2 h₃ h₄

end Run

end DH5.Line.Outward
end
