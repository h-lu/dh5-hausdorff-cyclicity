module

public import Solution.OuterLeg

/-! ### The return from the outlet through the lower vertical ray -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart

def Cuts.start (u : Cuts) (C : Orbit) := Left.start (V C u.s)

structure FiniteArc (p : Params) (C : Orbit) (u : Cuts) (z m : ℝ → ℝ) : Prop where
  leg : OutLeg p C u z
  route : Route (normalField p) (u.start C) (Upper.start (Upper.W C u.b)) u.X m
  arrives : m u.X = u.b
  first : deriv m u.X * deriv u.lower u.b =
    deriv (Bottom.cross p) (left C 64)*deriv (along z) u.X
  second : bend m u.X = bend (along z) u.X + bend (Bottom.cross p) (left C 64) *
    deriv (along z) u.X - bend u.lower u.b * deriv m u.X

variable {p : Params} {C : Orbit} {u : Cuts} {z m : ℝ → ℝ}

theorem Joined.finite (e : Joined p C u) (h : OutLeg p C u z)
    (hb : Bottom.Gate p) (hi : Bottom.W C (-Bottom.a) ∈ Bottom.inputs)
    (hn : 0 < deriv u.lower u.b) : ∃ m, FiniteArc p C u z m := by
  have hr : Route ((-1:ℝ) • normalField p) (Upper.start (Upper.W C u.b))
      (point (-64)) u.b u.lower := e.reverse.route
  let f := Bottom.cross p
  let g := along z
  have hs : -g u.X/64 ∈ Bottom.inputs := by rw [show g = along z from rfl,h.arrives e,Bottom.enter e.orbit]; exact hi
  have hf : Route (normalField p) (point 64) (point (-64)) (g u.X) f := Bottom.cross_route hb hs
  have hg := h.route e
  have he : (f ∘ g) u.X = u.lower u.b := by
    change f (along z u.X) = (u.z ∘ Finite.slope) u.b
    rw [h.arrives e,e.reverse.arrives]; exact Bottom.depart e.orbit
  obtain ⟨v,hv⟩ := hr.1.inverse hn.ne'
  have hi' := hr.inverse hv
  rw [smul_smul,neg_mul_neg,one_mul,one_smul,← he] at hi'
  have ha : deriv f (g u.X) ≠ 0 := neg_ne_zero.mp (Bottom.cross_bound hb hs).1.ne'
  have hd : 0 < deriv g u.X := by
    rw [show g = along z from rfl,(h.jets e).1]
    exact mul_pos (mul_pos e.outlet.sign (Real.exp_pos _)) e.outlet.s_pos
  have hk : deriv (f ∘ g) u.X ≠ 0 := by rw [d_comp hf.1 hg.1]; exact mul_ne_zero ha hd.ne'
  have hw : deriv v ((f ∘ g) u.X) ≠ 0 := by rw [he,hv.first]; exact inv_ne_zero hn.ne'
  refine ⟨v ∘ f ∘ g,h,hi'.comp (hf.comp hg),by rw [comp_apply,he,hv.inv],?_,?_⟩
  · rw [d_comp hi'.1 (hf.comp hg).1,he,hv.first,d_comp hf.1 hg.1,show g u.X = Chart.left C 64 from h.arrives e]
    unfold f g; field_simp
  rw [bend_comp hi'.1 (hf.comp hg).1 hw hk,d_comp hi'.1 (hf.comp hg).1,he,hv.first,
    bend_comp hf.1 hg.1 ha hd.ne',d_comp hf.1 hg.1,show g u.X = Chart.left C 64 from h.arrives e]
  have hh := hv.second
  rw [show bend v (u.lower u.b) = -bend u.lower u.b / deriv u.lower u.b from
    (eq_div_iff hn.ne').mpr hh]
  unfold f g
  ring

theorem Joined.section (e : Joined p C u) :
    Section (normalField p) C (u.start C) u.X ∧ 0 < flux (normalField p) (u.start C) u.X := by
  have hv := pos_V e.orbit.2 u.s
  have hd : HasDerivAt (u.start C) ((-V C u.s)⁻¹ • ((0:ℝ),Real.exp u.X)) u.X :=
    ((hasDerivAt_const u.X (1:ℝ)).prodMk (Real.hasDerivAt_exp u.X)).const_smul ((-V C u.s)⁻¹)
  have he : u.start C u.X = point u.s (-V C u.s) := by rw [Cuts.start,Left.start,e.exp_X]
  have hs := e.outlet.s_pos
  have hp := e.outlet.inside (right_mem_Icc.mpr e.outlet.lt.le)
  have hf : 0 < flux (normalField p) (u.start C) u.X := by
    rw [flux,he,hd.deriv,e.exp_X,Chart.eval _ _ (neg_ne_zero.mpr hv.ne')]
    dsimp [det2]
    rw [show num p u.s (-V C u.s) = LogSlope.rise p u.s (V C u.s) by
      unfold num LogSlope.rise; ring]
    simp only [mul_zero,zero_mul,zero_sub,inv_neg,neg_mul,neg_neg]
    rw [neg_sq]
    positivity
  exact ⟨⟨he.symm ▸ (hit_V e.orbit.2 u.s).2,by unfold Cuts.start Left.start point; fun_prop,
    hf.ne'⟩,hf⟩

end DH5.Infinity
end
