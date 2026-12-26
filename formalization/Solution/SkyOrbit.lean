module

public import Solution.SkyFrame

/-! ### The actual orbit as a logarithmic radial graph on the upper half-plane -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Sky

def invRadius (p : Params) (c : ℝ) (Γ : Orbit) (s : ℝ) :=
  rad Γ 0 (direction p c s)
def graph (p : Params) (c : ℝ) (Γ : Orbit) (s : ℝ) :=
  -Real.log (invRadius p c Γ s)

variable {p : Params} {c s : ℝ} {Γ : Orbit} (g : GSimple p c)
    (hc : marked (normalField p) 0 Γ)
include g hc

theorem radius_pos (s : ℝ) : 0 < invRadius p c Γ s :=
  (rad_hit hc.2 (direction_ne g.2.2.2.2.ne' s)).1

theorem radius_eq (s : ℝ) :
    Real.exp (graph p c Γ s) = (invRadius p c Γ s)⁻¹ := by
  rw [graph,Real.exp_neg,Real.exp_log (radius_pos g hc _)]

theorem hit (s : ℝ) : point p c s (graph p c Γ s) ∈ Γ := by
  rw [point_eq,radius_eq g hc]
  simpa only [zero_add] using! (rad_hit hc.2 (direction_ne g.2.2.2.2.ne' s)).2

theorem contact {n : Point}
    (hn : Support (normalField p) Γ 0 (point p c s (graph p c Γ s)) n) :
    form n (direction p c s) = invRadius p c Γ s := by
  have ht := hn.level
  rw [sub_zero,point_eq,form_smul,radius_eq g hc,inv_mul_eq_div,div_eq_iff (radius_pos g hc _).ne',one_mul] at ht
  exact ht

theorem form_diff {n : Point}
    (hn : Support (normalField p) Γ 0 (point p c s (graph p c Γ s)) n) (t : ℝ) :
    form n (direction p c t) = invRadius p c Γ s +
      -(F p c s (graph p c Γ s)*invRadius p c Γ s)*(t-s) := by
  let u := fun z => (z-s)*F p c s (graph p c Γ s)+graph p c Γ s
  have he : u s = graph p c Γ s := by simp [u]
  have hd : HasDerivAt u (F p c s (u s)) s := by
    rw [he]
    simpa only [one_mul] using! (((hasDerivAt_id' s).sub_const s).mul_const
      (F p c s (graph p c Γ s))).add_const (graph p c Γ s)
  have hv := (frame g).equation (mem_univ (s,u s)) hd
  have hw : HasDerivAt (fun r => form n (point p c r (u r))) 0 s := by
    have hx : HasDerivAt (fun r => (point p c r (u r)).1)
        (rate p c s (u s) • (normalField p).eval (point p c s (u s))).1 s := hv.fst
    have hy : HasDerivAt (fun r => (point p c r (u r)).2)
        (rate p c s (u s) • (normalField p).eval (point p c s (u s))).2 s := hv.snd
    convert! (hx.const_mul n.1).add (hy.const_mul n.2) using 1
    exact (show 0 = form n (rate p c s (u s) • (normalField p).eval (point p c s (u s))) by
      rw [form_smul,he,hn.tangent,mul_zero])
  let a := n.1*(-1/D p c)+n.2*(c*(-1/D p c))
  have ha : (fun r => form n (direction p c r)) =
      fun r => form n (direction p c s)+a*(r-s) := by
    funext r
    dsimp [a,form,direction,back]; ring
  have hb := (((hasDerivAt_id' s).sub_const s).const_mul a).const_add
    (form n (direction p c s))
  rw [show (fun r => form n (point p c r (u r))) =
    fun r => Real.exp (u r)*(form n (direction p c s)+a*(r-s)) by
      funext r; rw [point_eq,form_smul,congrFun ha r]] at hw
  have hh := (hd.exp.mul hb).unique hw
  rw [he,sub_self,mul_zero,add_zero,mul_one,contact g hc hn] at hh
  have hk : a = -(F p c s (graph p c Γ s)*invRadius p c Γ s) := by
    apply mul_left_cancel₀ (Real.exp_pos (graph p c Γ s)).ne'
    linear_combination hh
  rw [congrFun ha t,contact g hc hn,hk]

theorem envelope : Envelope (invRadius p c Γ)
    (fun s => -(F p c s (graph p c Γ s)*invRadius p c Γ s)) := by
  intro s t
  obtain ⟨n,hn⟩ := support_exists hc (hit g hc s)
  rw [← form_diff g hc hn]
  exact hn.le_rad hc.2 _

theorem ode (s : ℝ) : HasDerivAt (graph p c Γ) (F p c s (graph p c Γ s)) s := by
  have hh := (envelope g hc).continuous
  have ht : Continuous (graph p c Γ) := (hh.log (fun t => (radius_pos g hc t).ne')).neg
  have he := (envelope g hc).deriv (Continuous.neg (Continuous.mul
    ((regular g).continuous.comp (continuous_id.prodMk ht)) hh)) s
  have hp := radius_pos g hc s
  convert! (he.log hp.ne').neg using 1
  field_simp

end DH5.Line.Sky
end
