module

public import Solution.TimeRight

/-! ### Conversion of both projected flights to the common comparison variables -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {p : Params} {c σ K x z ω D : ℝ} {d : Shot} {g y : ℝ → ℝ}

def scaled (y : ℝ → ℝ) (z t : ℝ) := Real.exp (y t-z)

theorem rescale (p : Params) (c σ y z : ℝ) (hj : Line.j p c = unit p c^2) :
    Times.speed (A p c) (σ*(Line.d p c*v z)) (unit p c^2*v z^2) (Real.exp (y-z)) =
      Lane.P (coeff p c σ) y := by
  rw [Times.speed,Lane.P]
  simp only [coeff,hj,v,Real.exp_neg,Real.exp_sub]
  have := Real.exp_pos z
  have := Real.exp_pos y
  field_simp

theorem clock (e : Estimate (coeff p c σ) (unit p c) K ω d g x y D)
    (hj : Line.j p c = unit p c^2) (z : ℝ) :
    Times.Clock (A p c) (σ*(Line.d p c*v z)) (unit p c^2*v z^2)
      (Real.exp (y 0-z)) (K*unit p c*v z) d.T (scaled y z) := by
  refine ⟨e.sh.duration,rfl,?_,fun _ _ => Real.exp_pos _,?_,?_⟩
  · rw [scaled,Real.exp_sub,e.finish,v,Real.exp_neg,div_eq_mul_inv]
  · intro t ht
    rw [scaled,rescale _ _ _ _ _ hj]
    exact e.sh.positive ht
  intro t ht
  rw [show scaled y z t = Real.exp (y t-z) from rfl,← Times.speed_eq (Real.exp_pos _),rescale _ _ _ _ _ hj]
  convert! ((e.sh.ode t ht).sub_const z).exp using 1
  ring

theorem log_ratio {D E L R : ℝ} (hd : 0 < D) (he : 0 < E) (hl : 0 < L)
    (h : E*L ≤ 2*R*D) : Real.log E-Real.log D ≤ Real.log (2*R/L) := by
  rw [← Real.log_div he.ne' hd.ne']
  exact Real.log_le_log (div_pos he hd) ((div_le_div_iff₀ hd hl).mpr h)

section
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}
    {y Y : ℕ → ℝ → ℝ} {D E : ℕ → ℝ}
variable (e : Complete l p c Γ z k K M B j x d t f g u y Y D E)
include e

theorem Complete.impossible (h : ∀ᶠ i in l, boundV p c Y i) : False := by
  obtain ⟨C,hC,hT⟩ := e.time
  have hr := e.right_end
  have h₀ := hr.pow 2
  have h₁ := hr.const_mul K
  have h₂ := (e.seq.lim.quad.mono_left e.le).mul_const (K^2)
  rw [zero_pow (by decide : 2 ≠ 0)] at h₀
  rw [mul_zero] at h₁
  rw [zero_mul] at h₂
  obtain ⟨i,hn,hp,hv,hj,ha,hb,hk,hq,he,hs,hu,ht⟩ :=
    (e.neg.and (e.pos.and (h.and (e.unit_j.and
      (((e.seq.lim.quad.mono_left e.le).eventually_lt_const
        (by norm_num : (0:ℝ)<1/10000)).and ((h₀.eventually_lt_const
          (by norm_num : (0:ℝ)<1/10000)).and ((h₁.eventually_lt_const (half_pos one_pos)).and
            ((h₂.eventually_lt_const one_pos).and (e.endpoints.and
              ((e.ratio.eventually (eventually_ge_atTop 1000000000)).and
              ((e.projected_gap.eventually (eventually_ge_atTop (1000000000*(C+1)))).and
                hT))))))))))).exists
  let X := Y i 0
  let r := Real.exp (y i 0-X)
  let m := scale p c i
  let b := m^2*v X^2
  let a := Line.d (p i) (c i)*v X
  let q := A (p i) (c i)
  have hm : 0 < m := hn.sh.basic.pos
  have hX := vp X
  have hL : Times.Clock q (-a) b r (K*m*v X) (d i).T (scaled (y i) X) := by
    simpa only [neg_one_mul] using clock hn hj X
  have hR : Times.Clock q a b 1 (K*m*v X) (t i).T (scaled (Y i) X) := by
    simpa only [one_mul,show Y i 0-X = 0 from sub_self _,Real.exp_zero] using clock hp hj X
  have hLe : Times.speed q (-a) b r = speed p c (-1) y i := by
    simpa only [neg_one_mul] using rescale (p i) (c i) (-1) (y i 0) X hj
  have hRe : Times.speed q a b 1 = speed p c 1 Y i := by
    simpa only [one_mul,sub_self,Real.exp_zero] using rescale (p i) (c i) 1 X X hj
  have hh : Real.log r = y i 0-X := Real.log_exp _
  have H : Times.Comparison q a b r (K*m*v X) (d i).T (t i).T C (scaled (y i) X) (scaled (Y i) X) := by
    refine ⟨hL,hR,?_,by unfold b; positivity,?_,ha.le,hs,?_,?_,hC,hh.symm ▸ hu,?_,?_⟩
    · exact le_of_eq (neg_mul (1.2:ℝ) b) |>.trans hv
    · rw [mul_pow] at hb; exact hb.le
    · rw [mul_assoc]; exact hk.le
    · have hb : 0 < b := by unfold b; positivity
      have hv' := mul_lt_mul_of_pos_right hq hb
      change q*K^2*b < 1*b at hv'
      unfold b at *
      linarith only [hv']
    · rw [hLe,hRe]; exact he.1
    rw [hLe,hRe,hh]
    have h₃ := log_ratio hn.dpos hp.dpos (speed_pos hn) he.2
    unfold X speed at *
    linarith only [ht,h₃]
  exact H.impossible

end

end DH5.Line.Regular
end
