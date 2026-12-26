module

public import Solution.FlightLimits

/-! ### Multiplier comparison at the right cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Finite

open Track Chart

variable {p : Params} {C : Orbit} {b : ℝ} {d : Shot} {z : ℝ → ℝ}

theorem balance (h : marked (normalField p) 0 C)
    (ha : Section (normalField p) C (Upper.start (level C b)) b)
    (hp : Bottom.Gate p) (he : Bottom.W C (-Bottom.a) ∈ Bottom.inputs)
    (hd : Upper.Passage p C b d) (hz : Leg p C b z)
    (hn : 0 < deriv (z ∘ slope) b) (hs : 0 < step (Upper.flight C b d) b)
    (hf : 1 ≤ floquetMultiplier (normalField p) C) :
    step (Upper.flight C b d) b * deriv (z ∘ slope) b ≤
      LogSlope.gain p C (-1) 64 * (Bottom.factor p * 64) := by
  let f := Upper.flight C b d
  let g := Scalar.transfer (LogSlope.rhs p) (-1) 64
  let k := Bottom.bridge p
  have hi := LogSlope.act h (by norm_num : (-1:ℝ) < 64)
  have h₁ : Route (normalField p) (Upper.start (level C b)) (LogSlope.point (-1)) b f := hd.route
  have hx : f b = LogSlope.value C (-1) := hd.endpoint
  have hy : g (f b) = LogSlope.value C 64 := hx.symm ▸ hi.endpoint
  have h₂ : Route (normalField p) (LogSlope.point (-1)) (LogSlope.point 64) (f b) g :=
    hx.symm ▸ hi.route
  have hj : - -Real.exp (g (f b))/64 ∈ Bottom.inputs := by
    rw [hy,LogSlope.exp_value h.2]; exact (Bottom.enter h).symm ▸ he
  have h₃ : Route (normalField p) (LogSlope.point 64) (point (-64)) (g (f b)) k :=
    Bottom.bridge_route hp hj
  have hm : k (g (f b)) = (z ∘ slope) b := by
    rw [hy,hz.arrives]
    unfold k Bottom.bridge
    rw [LogSlope.exp_value h.2]
    exact Bottom.depart h
  have ht : Compare (normalField p) (Upper.start (level C b)) (point (-64)) b
      ((k ∘ g) ∘ f) (z ∘ slope) := ⟨(h₃.comp h₂).comp h₁,hz.route,hm,hn.ne'⟩
  have hu := (ht.normal rfl ha h).1 hf
  rw [le_div_iff₀ hn,one_mul,d_comp (h₃.1.comp _ h₂.1) h₁.1,d_comp h₃.1 h₂.1] at hu
  have h₄ : deriv g (f b) = LogSlope.gain p C (-1) 64 := by rw [hx]; exact hi.first
  have h₅ : deriv k (g (f b)) ≤ Bottom.factor p * 64 := by
    rw [show k = Bottom.bridge p from rfl,Bottom.bridge_d hp hj]
    apply mul_le_mul (Bottom.cross_bound hp hj).2.1 _ (Real.exp_pos _).le
      (by unfold Bottom.factor; positivity)
    rw [hy,LogSlope.exp_value h.2]
    exact Bottom.left_bound h he
  have hd' := inv_pos.mp (show 0 < (deriv f b)⁻¹ from hs)
  rw [h₄] at hu
  change (deriv f b)⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ hd']
  refine hu.trans ?_
  rw [mul_comm _ (deriv f b),mul_comm (deriv k _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₅
    (LogSlope.gain_pos _ _ _ _).le) hd'.le

end DH5.Finite
end
