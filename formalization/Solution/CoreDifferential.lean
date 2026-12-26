module

public import Solution.CoreJet

/-! ### Flux, slope and curvature identities along a central transit -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

abbrev v (s : Data) (z : ℝ → ℝ) (t : ℝ) := V s t (z t)
abbrev k (s : Data) (z : ℝ → ℝ) (t : ℝ) := F s t (z t)
abbrev n (s : Data) (z : ℝ → ℝ) (t : ℝ) := N s t (z t)
abbrev w (s : Data) (z : ℝ → ℝ) (t : ℝ) := Vz s t (z t)
abbrev u (s : Data) (z : ℝ → ℝ) (t : ℝ) := Vt s t (z t)
abbrev d (s : Data) (z : ℝ → ℝ) (t : ℝ) := Dv s t (z t)
def vp (s : Data) (z : ℝ → ℝ) (t : ℝ) := u s z t+w s z t*k s z t
def fluxLog (s : Data) (z j : ℝ → ℝ) (t : ℝ) := Real.log (v s z t*j t)
def bendTerm (s : Data) (z j m : ℝ → ℝ) (t : ℝ) := m t+w s z t*j t/v s z t

variable {s : Data} {z j m : ℝ → ℝ} {x y t : ℝ}
namespace Arc
variable (e : Arc s z x y) (ht : t ∈ Icc x y)
include e ht

theorem kv : k s z t*v s z t = n s z t := div_mul_cancel₀ _ (e.speed _ ht).ne'

theorem v_d : HasDerivAt (v s z) (vp s z t) t := by
  have hd := hasDerivAt_id' t
  have hz := e.ode _ ht
  convert! (((((hd.pow 2).const_mul s.p).sub (hd.const_mul s.b)).add_const s.a).add
    (hz.mul (((hd.const_mul s.B).const_add s.f).add (hz.const_mul s.C)))) using 1
  dsimp [vp,u,w,k,Vt,Vz]; ring

theorem n_d : HasDerivAt (n s z) (z t+t*k s z t) t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul (e.ode _ ht)).add_const s.H)

theorem w_d : HasDerivAt (w s z) (s.B+2*s.C*k s z t) t := by
  simpa only [mul_one] using! ((((hasDerivAt_id' t).const_mul s.B).const_add s.f).add
    ((e.ode _ ht).const_mul (2*s.C)))

theorem d_d : HasDerivAt (d s z) (2*s.p+s.B*k s z t+1) t := by
  simpa only [mul_one] using! (((((hasDerivAt_id' t).const_mul (2*s.p)).sub_const s.b).add
    ((e.ode _ ht).const_mul s.B)).add (hasDerivAt_id' t))

theorem k_d : HasDerivAt (k s z)
    ((z t+(t-vp s z t)*k s z t)/v s z t) t := by
  convert! (e.n_d ht).fun_div (e.v_d ht) (e.speed _ ht).ne' using 1
  have hv : 0 < v s z t := e.speed _ ht
  rw [← e.kv ht]
  field_simp; ring

end Arc

namespace Jet
variable (e : Jet s z x y j m) (ht : t ∈ Icc x y)
include e ht

theorem flux_d : HasDerivAt (fluxLog s z j) (d s z t/v s z t) t := by
  have hv : 0 < v s z t := e.speed _ ht
  have hj := e.pos _ ht
  convert! ((e.v_d ht).mul (e.dj _ ht)).log (mul_pos hv hj).ne' using 1
  change (u s z t+t)/v s z t = (vp s z t*j t+v s z t*
    ((t-w s z t*k s z t)/v s z t*j t))/(v s z t*j t)
  unfold vp
  field_simp; ring

theorem bend_d : HasDerivAt (bendTerm s z j m)
    ((s.B*v s z t-w s z t*d s z t)*j t/(v s z t)^2) t := by
  have hv : 0 < v s z t := e.speed _ ht
  convert! (e.dm _ ht).add (((e.w_d ht).mul (e.dj _ ht)).div (e.v_d ht) hv.ne') using 1
  simp only [Pi.mul_apply,G₂,G,d,Dv,v,w,k,Vz,vp,u]
  change 0 < V s t (z t) at hv
  field_simp; ring

end Jet

end DH5.Line.Core
end
