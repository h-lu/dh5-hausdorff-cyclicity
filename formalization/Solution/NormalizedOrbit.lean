module

public import Solution.Rotation
public import Solution.Normalization

/-! ### Normalized data for a marked orbit, including the return multiplier -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

abbrev Basis2 := Point ≃ₗ[ℝ] Point

def pull (m : Point) (B : Basis2) (C : Orbit) := (affine m B).symm '' C

structure Reduction (X : QuadField) (m : Point) (C : Orbit) (p : Params) (B : Basis2) : Prop where
  orbit : marked X m C
  pos : 0 < tr X m / 2
  spec : spectrum X m (tr X m / 2) p.ε
  bounds : Focus.Bounds p
  rep : ∀ z, X.eval (m + B z) = (tr X m/2) • B ((normalField p).eval z)

namespace Reduction
variable {X : QuadField} {m : Point} {C : Orbit} {p : Params} {B : Basis2}

theorem exists_of (h : marked X m C) (hz : X.eval m = 0) (ht : 0 < tr X m)
    (he : ratio X m < 1/24) : ∃ p B, Reduction X m C p B := by
  have hs := spectrum_of_discr hz ht.ne' (h.discr hz)
  have hp := half_pos ht
  obtain ⟨p,B,hu,ha,hb⟩ := Focus.single_field hp hs ⟨_,h⟩ he
  exact ⟨p,B,h,hp,by rwa [hu],ha,hb⟩

variable (h : Reduction X m C p B)
include h

theorem push : X = (normalField p).pushforward (affine m B) (tr X m/2) :=
  eq_push (by simpa only [affine_apply,affine_linear] using h.rep)

theorem mark : marked (normalField p) 0 (pull m B C) := marked_pull h.pos h.rep h.orbit

theorem mult : floquetMultiplier X C = floquetMultiplier (normalField p) (pull m B C) := by
  have he := QuadField.floquetMultiplier_pushforward (A := affine m B) h.pos
    (normalField p) (pull m B C)
  rw [← h.push,show affine m B '' pull m B C = C by rw [pull,image_image]; simp] at he
  exact he

theorem linear (z : Point) :
    B.symm (X.fderivCLM m z) =
      (tr X m/2) • ((B.symm z).1-p.ε^2*(B.symm z).2,(B.symm z).1+(B.symm z).2) := by
  let l := tr X m/2
  have hd (v : Point) :
      X.eval (m + v) = l • B ((normalField p).eval (B.symm v)) := by
    rw [← h.rep,B.apply_symm_apply]
  have ha := hd z
  have hb := hd (-z)
  rw [eval_add,h.spec.1,zero_add] at ha
  rw [eval_add,h.spec.1,zero_add,map_neg,map_neg,show quad X (-z) = quad X z by
    simpa using (quad_smul X (-1) z)] at hb
  have hc := congrArg (fun y => B.symm y) ha
  have hd' := congrArg (fun y => B.symm y) hb
  simp only [map_smul,map_add,map_neg,B.symm_apply_apply] at hc hd'
  change _ = l • _
  ext
  · have hu := congrArg Prod.fst hc
    have hv := congrArg Prod.fst hd'
    dsimp [normalField,QuadField.eval] at hu hv ⊢
    linear_combination (hu-hv)/2
  have hu := congrArg Prod.snd hc
  have hv := congrArg Prod.snd hd'
  dsimp [normalField,QuadField.eval] at hu hv ⊢
  linear_combination (hu-hv)/2

theorem quadratic (z : Point) :
    B.symm (quad X z) = (tr X m/2) • quad (normalField p) (B.symm z) := by
  have ha := h.rep (B.symm z)
  rw [B.apply_symm_apply,eval_add,h.spec.1,zero_add] at ha
  have hc := congrArg B.symm ha
  rw [map_add,map_smul,B.symm_apply_apply,h.linear] at hc
  rw [← add_left_cancel_iff (a := (tr X m/2) • ((B.symm z).1-p.ε^2*(B.symm z).2,
    (B.symm z).1+(B.symm z).2)),hc,← smul_add]
  congr 1
  ext <;> dsimp [QuadField.eval,quad,normalField] <;> ring
end Reduction

end DH5
end
