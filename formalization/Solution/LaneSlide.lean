module

public import Solution.LaneFlux

/-! ### The side maps with the terminal height in central units -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def factor (u : ℝ) (d : Shot) := ρ (d.r d.T)/u^2
def speed (q : Data) (d : Shot) := V q (d.r d.T) (d.w d.T)
def input (q : Data) (j : ℝ → ℝ) (d : Shot) := Plane.initial (law q) j (d.r 0)
def turn (q : Data) (j : ℝ → ℝ) (d : Shot) :=
  deriv (Plane.initial (law q) j) (d.r 0)/input q j d

structure Launch (p : Params) (c σ K : ℝ) (Γ : Orbit) (j : ℝ → ℝ) (x : ℝ) (d : Shot) : Prop
    extends Passage p c σ K Γ (gate p c σ j x) d where
  regular : ContDiffAt ℝ 3 j x

structure Slide (p : Params) (c σ K : ℝ) (Γ : Orbit) (j : ℝ → ℝ) (x : ℝ) (d : Shot)
    (g : ℝ → ℝ) : Prop extends Launch p c σ K Γ j x d where
  route : Route ((-σ) • normalField p) (gate p c σ j) (Core.point p c (σ*K)) x g
  endpoint : g x = Core.graph p c Γ (σ*K)
  neg : deriv g x < 0
  jets : ∃ a b n f, Jacobi (coeff p c σ) (unit p c) d.T d.r d.w j a b n f ∧
    deriv g x = factor (unit p c) d*deriv f x ∧ bend g x = bend f x

variable {p : Params} {c σ K x : ℝ} {Γ : Orbit} {d : Shot} {j g : ℝ → ℝ}
namespace Launch
variable (e : Launch p c σ K Γ j x d)
include e

theorem first : d.r 0 = x := by
  apply Real.exp_injective
  rw [e.ξ,gate,(coordinates e.scale.root _ _ _).1,← mul_assoc,← sq,e.sign,one_mul]

theorem height : d.w 0 = j x := by
  have hh := e.η
  rw [e.first,gate,(coordinates e.scale.root _ _ _).2] at hh
  exact mul_left_cancel₀ (ρp x).ne' hh

theorem vel (he : Core.At p c Γ (σ*K)) :
    speed (coeff p c σ) d = Core.V (Core.data p c) (σ*K) (Core.graph p c Γ (σ*K))/K^2 := by
  let z := point p c σ (d.r d.T) (d.w d.T)
  have h₀ := coordinates e.scale.root (d.r d.T) (d.w d.T) σ
  have hx : Line.x p c z = unit p c*(σ*K) := by rw [show Line.x p c z = _ from h₀.1,e.finish]; ring
  have hv := Core.vx e.scale z hx
  rw [show y p c z = d.Z from h₀.2,← e.floor he] at hv
  rw [speed,← horiz e.scale.root e.sign,hv,v,Real.exp_neg,e.finish]
  have := e.scale.pos
  have := e.pos
  field_simp

theorem factor_eq : factor (unit p c) d = K^2/(1+K*unit p c) := by
  rw [factor,ρ_eq,e.finish]
  have := e.scale.pos
  have := e.pos
  field_simp

theorem slide (hc : Core.At p c Γ (σ*K)) (hi : 0 < input (coeff p c σ) j d) :
    ∃ g, Slide p c σ K Γ j x d g := by
  have hp : 0 < speed (coeff p c σ) d := e.vel hc ▸ div_pos hc.speed (pow_pos e.pos _)
  have hr := e.arc.equation
  obtain ⟨s,t,hs,ht,hh⟩ := hr
  have hj : ContDiffAt ℝ 3 j (d.r 0) := e.first.symm ▸ e.regular
  have h₀ : d.w 0 = j (d.r 0) := by rw [e.height,e.first]
  obtain ⟨a,b,n,f,hu,hf⟩ := Plane.transfer (smooth _) hj h₀ hs ht e.arc.duration hh
    hi.ne' (neg_ne_zero.mpr hp.ne') (frame e.scale.root e.sign)
  have hz : Jacobi (coeff p c σ) (unit p c) d.T d.r d.w j a b n f :=
    ⟨e.flight,hu,h₀,hi,hp⟩
  let F := factor (unit p c) d
  have hF : 0 < F := div_pos (ρp _) (pow_pos e.scale.pos _)
  let g := (fun z => F*z) ∘ f
  have hg : C2 g (d.r 0) := (Outward.linear F _).1.comp _ hf.1
  have ha : Route ((-σ) • normalField p) (gate p c σ j) (Core.point p c (σ*K)) (d.r 0) g := by
    apply hf.reparam (g := id) (by unfold C2; fun_prop) rfl hg (Eventually.of_forall fun _ => rfl)
    filter_upwards with t
    unfold g
    rw [comp_apply,id_eq,Core.point,point,e.finish]
    dsimp [F,factor]
    have := e.scale.pos
    congr 2
    · ring
    field_simp
  have hd : deriv g (d.r 0) = F*deriv f (d.r 0) := by
    unfold g; rw [d_comp (Outward.linear F _).1 hf.1,(Outward.linear F _).2.1]
  have hb : bend g (d.r 0) = bend f (d.r 0) := by
    obtain ⟨h₁,h₂,h₃⟩ := Outward.linear F (f (d.r 0))
    unfold g; rw [bend_comp h₁ hf.1 (h₂.trans_ne hF.ne') hz.neg.ne,h₃,zero_mul,zero_add]
  have he : g (d.r 0) = Core.graph p c Γ (σ*K) := by
    unfold g
    rw [comp_apply,hz.endpoint,e.floor hc,Shot.Z]
    unfold F factor; ring
  have hn := hz.neg
  rw [e.first] at ha hd hb he hn
  exact ⟨g,e,ha,he,hd.trans_lt (mul_neg_of_pos_of_neg hF hn),a,b,n,f,hz,hd,hb⟩

end Launch

end DH5.Line.Lane
end
