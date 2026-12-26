module

public import Solution.LaneData

/-! ### Extracting corrected velocity and autonomous motion -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def Tilt (j : ℝ → ℝ) (x ω : ℝ) :=
  |deriv j x| ≤ 3*θ x ∧ |dd j x| ≤ 5*θ x ∧ (θ x ≤ ω → deriv j x ≤ -0.9*θ x)

variable {p : Params} {c σ K x : ℝ} {Γ : Orbit} {d : Shot} {j g : ℝ → ℝ}
variable {ω : ℝ}

theorem Slide.evaluate (e : Slide p c σ K Γ j x d g)
    (hm : Mouth (coeff p c σ) j x ω) (hz : Tilt j x ω)
    (he : Narrow (coeff p c σ) (unit p c) d.T d.r d.w ω)
    (hs : Ew (-0.01) d.T ≤ speed (coeff p c σ) d)
    (ht : 100*Ew (-0.78) d.T ≤ 1)
    (hu : rem ω d.T ≤ Ew (-0.01) d.T)
    (hf : 1 ≤ factor (unit p c) d) (hg : -deriv g x ≤ Ew (-0.9) d.T)
    (hp : |(coeff p c σ).p| ≤ ω^2/10) (ho : offset (coeff p c σ) x ≤ ω^2/10) :
    ∃ y D, Estimate (coeff p c σ) (unit p c) K ω d g x y D := by
  obtain ⟨y,hy⟩ := he.shadow hs ht
  obtain ⟨a,b,n,f,h,h₁,h₂⟩ := e.jets
  have hb : b 0 = deriv j x := h.y₀.trans (by rw [e.first])
  have hT : Transfer (coeff p c σ) (unit p c) d.T d.r d.w j a b n f ω y := by
    refine { h, hy with mouth := by rwa [e.first]
                        tilt := by rw [hb,e.first]; exact hz.1
                        curve0 := by rw [e.first]; exact hz.2.1
                        excess := hs
                        end_slope := ?_ }
    rw [h₁,← e.first,← mul_neg] at hg
    exact (le_mul_of_one_le_left (neg_nonneg.mpr h.neg.le) hf).trans hg
  let D := velocity (coeff p c σ) d.T d.r d.w a
  have hω := he.pos
  have hw : ω^2/10 ≤ ω := by
    linarith only [sq_le hω.le (he.small.trans (by norm_num [cap])),hω]
  have ho' : offset (coeff p c σ) (d.r 0) ≤ ω := e.first ▸ ho.trans hw
  have hj : C2 j (d.r 0) := by rw [e.first]; exact e.regular.of_le (by norm_num)
  have hd := hT.upper
  rw [e.first] at hd
  have hD : D ≤ ω^2 := by
    unfold D; linarith only [hd,hp,ho,sq_nonneg ω]
  refine ⟨y,D,hy,by rw [hy.finish,e.finish],by rw [← e.first]; exact hy.start_off,e.neg,hT.dpos,
    hD,hd,hT.rel,by rw [← e.first]; exact hT.absolute_error (hp.trans hw) ho',
    by rw [← e.first]; exact hT.start_diff,?_,?_,?_⟩
  · have ha := hT.amp_bounds (hp.trans hw) ho' hD hu
    have hw : amplitude (unit p c) d g x D = D*(-deriv f (d.r 0))*ρ (d.r d.T)/free d.r d.w d.T := by
      rw [amplitude,raw,h₁,← e.first,factor]
      have := e.scale.pos
      rw [div_div_eq_mul_div]
      congr 1
      field_simp
    rw [hw,← e.first]
    exact ha
  · rw [show curvature g x D = curvature f x D by rw [curvature,curvature,h₂],← e.first]
    exact hT.curv_bounds hj (hp.trans hw) ho' hD
  intro hB hx
  rw [← e.first]
  exact hT.right_error (hp.trans hw) ho' (e.first ▸ hx) hB
    (by rw [hb,e.first]; exact hz.2.2 hx)

end DH5.Line.Lane
end
