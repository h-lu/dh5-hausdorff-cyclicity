module

public import Solution.OutRun

/-! ### Uniform bounds for the variations up to the upper cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane Scalar intervalIntegral

variable {p : Params} {c a b t ω : ℝ} {Γ : Orbit}

def first (p : Params) (c : ℝ) (Γ : Orbit) (t : ℝ) :=
  G (coeff p c 1) t (graph p c Γ t)
def second (p : Params) (c : ℝ) (Γ : Orbit) (t : ℝ) :=
  G₂ (coeff p c 1) t (graph p c Γ t)

namespace Run
variable (e : Run p c Γ ω a b)
include e

theorem gs : GSimple p c := (e.stage a (left_mem_Icc.mpr e.span.le)).gs

theorem trace : Trace (region (coeff p c 1)) (F (coeff p c 1)) a b (graph p c Γ) :=
  fun _ h => ⟨(e.stage _ h).speed,(e.stage _ h).ode⟩

theorem one (ht : t ∈ Icc a b) :
    ∀ᶠ z in 𝓝 (graph p c Γ t), HasDerivAt (F (coeff p c 1) t) (G (coeff p c 1) t z) z :=
  ((Vw_d _ _ _).continuousAt.tendsto.eventually_const_lt (e.stage _ ht).speed).mono
    fun _ h => F_d h
theorem two (ht : t ∈ Icc a b) :
    HasDerivAt (G (coeff p c 1) t) (second p c Γ t) (graph p c Γ t) := G_d (e.stage _ ht).speed
theorem rate_pos (ht : t ∈ Icc a b) :
    0 < rate (coeff p c 1) t (graph p c Γ t) := div_pos (vp _) (e.stage _ ht).speed

theorem cont :
    ContinuousOn (first p c Γ) (uIcc a b) ∧ ContinuousOn (second p c Γ) (uIcc a b) := by
  have hh := effects (frame e.gs) (regular _) (G := G (coeff p c 1)) (H := G₂ (coeff p c 1))
    (a := a) (b := b) (u := graph p c Γ)
    (by rw [min_eq_left e.span.le,max_eq_right e.span.le]; exact e.trace)
    (by rw [uIcc_of_le e.span.le]; exact fun _ h => mul_pos (sub_pos.mpr e.span) (e.rate_pos h))
    (by rw [uIcc_of_le e.span.le]; exact fun _ h => e.one h)
    (by rw [uIcc_of_le e.span.le]; exact fun _ h => e.two h)
  exact ⟨hh.cont,hh.cont₂⟩

theorem estimates :
    let g := first p c Γ
    let h := second p c Γ
    Real.exp ((b-a)*(-3)) ≤ amplitude g a b ∧
    m b * amplitude g a b ≤ m a ∧
    |distortion g h a b| ≤ 800/ω := by
  intro g h
  let Y := fun t => Real.exp (Core.primitive g a b t)
  let B := Core.primitive (fun t => h t*Y t) a b
  have hd (t) (ht : t ∈ Icc a b) : HasDerivAt Y (Y t*g t) t :=
    (Core.primitive_d e.cont.1 t (by rwa [uIcc_of_le e.span.le])).exp
  have hp (t) : 0 < Y t := Real.exp_pos _
  have h₀ : Y a = 1 := by simp [Y,Core.primitive]
  have he : Y b = amplitude g a b := by unfold Y; rw [Core.primitive_eq right_mem_uIcc]; rfl
  have hu (t) (ht : t ∈ Icc a b) : -3 ≤ g t ∧ g t ≤ -(1-m t)-1/2 := (e.band _ ht).damping
  rw [← he]
  refine ⟨?_,?_,?_⟩
  · have hh := Core.lower_exp (u := Y) (K := -3) e.span.le (fun t ht =>
      ⟨_,hd _ ht,by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hu _ ht).1 (hp _).le⟩)
    rwa [h₀,one_mul] at hh
  · have hh := Core.dec (f := fun t => m t*Y t) e.span.le (fun t ht => by
      refine ⟨_,(m_d _).mul (hd _ ht),?_⟩
      unfold dm
      linarith only [mul_le_mul_of_nonneg_left (hu _ ht).2 (mul_pos (mp t) (hp t)).le,
        mul_pos (mp t) (hp t)])
    rwa [h₀,mul_one] at hh
  have hc : ContinuousOn Y (uIcc a b) := by
    rw [uIcc_of_le e.span.le]
    exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hb (t) (ht : t ∈ Icc a b) : HasDerivAt B (h t*Y t) t :=
    Core.primitive_d (e.cont.2.mul hc) t (by rwa [uIcc_of_le e.span.le])
  have hB : B b = distortion g h a b := by
    unfold B
    rw [Core.primitive_eq right_mem_uIcc,distortion]
    apply integral_congr
    intro t ht
    dsimp only [Y]
    rw [Core.primitive_eq ht]; rfl
  have hA : B a = 0 := by simp [B,Core.primitive]
  have hω := (e.band _ (left_mem_Icc.mpr e.span.le)).pos
  have hv (σ : ℝ) (hσ : σ^2 = 1) : σ*B b ≤ 800/ω := by
    have hh := Core.dec (f := fun t => σ*B t+(800/ω)*Y t) e.span.le (fun t ht => by
      refine ⟨_,((hb _ ht).const_mul σ).add ((hd _ ht).const_mul _),?_⟩
      have hm : σ*h t ≤ 400/ω := by
        have hq : |h t| ≤ 400/ω := (e.band _ ht).distortion
        rcases sq_eq_one_iff.mp hσ with hs|hs <;> rw [hs] <;>
          linarith only [(abs_le.mp hq).1,(abs_le.mp hq).2]
      have hk : g t ≤ -1/2 := by linarith only [(hu _ ht).2,ml t]
      have hr : σ*h t+(800/ω)*g t ≤ 0 := by
        rw [show (800:ℝ)/ω = 2*(400/ω) by ring]
        linarith only [hm,mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 400/ω)]
      linarith only [mul_nonpos_of_nonpos_of_nonneg hr (hp t).le])
    rw [h₀,hA] at hh
    linarith only [hh,mul_pos (by positivity : 0 < 800/ω) (hp b)]
  rw [← hB,abs_le]
  constructor <;> linarith only [hv 1 (by norm_num),hv (-1) (by norm_num)]

end Run

end DH5.Line.Outward
end
