module

public import Solution.SideScale

/-! ### Two smooth charts for the secant coefficients at the left end -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart
open Upper (Pack pack unpack)

abbrev Bundle := Pack × ℝ × ℝ × ℝ × ℝ

variable {ι : Type*} {l : Filter ι} {p : ι → Params} {c x r w b t : ι → ℝ} {a : ℝ}

theorem side_fine (hp : Tendsto (pack ∘ p) l (𝓝 0))
    (hs : Tendsto (fun i => pack (Left.scale (p i) (x i))) l (𝓝 0))
    (hc : Tendsto c l (𝓝 1)) (hx : Tendsto x l (𝓝 a)) (hb : Tendsto b l (𝓝 0))
    (hh : ∀ᶠ i in l, G (p i) (c i) = 0 ∧ 0 < x i ∧ 0 ≤ b i ∧ 0 ≤ t i ∧ t i ≤ 1 ∧
      |r i-1| ≤ b i^2*t i ∧ |w i| ≤ b i^2*t i) :
    ∀ᶠ i in l, Fine (M₀ (p i) (c i) (x i) (x i^2*w i)) (M₀ (p i) (c i) (x i*r i) 0)
      (M₁ (p i) (c i) (x i) (x i^2*w i)) (M₁ (p i) (c i) (x i*r i) 0) (b i*t i) := by
  have hr : Tendsto r l (𝓝 1) := small_pair (r := t) (x := fun _ => 1) tendsto_const_nhds hb
    (hh.mono fun _ hi => ⟨hi.2.2.2.2.1,hi.2.2.2.2.2.1⟩)
  have hw : Tendsto w l (𝓝 0) := small_pair (r := t) (x := fun _ => 0) tendsto_const_nhds hb
    (hh.mono fun _ hi => ⟨hi.2.2.2.2.1,by rw [sub_zero]; exact hi.2.2.2.2.2.2⟩)
  have ht := hh.mono fun _ hi => And.intro hi.2.2.1 hi.2.2.2.1
  have hd (v : ι → Pack) : ∀ᶠ i in l,
      dist (v i,c i,x i,(1:ℝ),w i) (v i,c i,x i,r i,(0:ℝ)) ≤ b i^2*t i := by
    filter_upwards [hh] with i hi
    simpa [Prod.dist_eq,Real.dist_eq,abs_sub_comm] using And.intro hi.2.2.2.2.2.1 hi.2.2.2.2.2.2
  have h₁ := hc.prodMk_nhds (hx.prodMk_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).prodMk_nhds hw))
  have h₂ := hc.prodMk_nhds (hx.prodMk_nhds (hr.prodMk_nhds
    (tendsto_const_nhds (x := (0:ℝ)))))
  by_cases ha : a = 0
  · subst a
    let f := fun v : Bundle => v.2.2.1*vM (unpack v.1) v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
    let g := fun v : Bundle => vD (unpack v.1) v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
    have he := fine_lim (K := f) (D := g) (by
        simp only [f,vM,vQ,vP,m₁,unpack]; fun_prop (disch := norm_num))
      (by
        simp only [g,vD,vS,vM,vQ,vP,m₁,Infinity.P',unpack]; fun_prop (disch := norm_num))
      (by norm_num [f]) (by norm_num [g,vD,vS,vM,vQ,vP,m₁,Infinity.P',unpack])
      (hs.prodMk_nhds h₁) (hs.prodMk_nhds h₂) hb ht (hd _)
    filter_upwards [he,hh,(hx.sub hc).eventually_ne (by norm_num : (0:ℝ)-1 ≠ 0),
      ((hx.mul hr).sub hc).eventually_ne (by norm_num : (0:ℝ)*1-1 ≠ 0)] with i hi hj hv hz
    have hv' : x i*1 ≠ c i := by rw [mul_one]; exact sub_ne_zero.mp hv
    have hs' := hj.2.1.ne'
    have h₃ := vM_eq (w := w i) hj.1 hs' hv'
    have h₄ := vD_eq (w := w i) hj.1 hs' hv'
    have h₅ := vM_eq (w := 0) hj.1 hs' (sub_ne_zero.mp hz)
    have h₆ := vD_eq (w := 0) hj.1 hs' (sub_ne_zero.mp hz)
    rw [mul_one] at h₃ h₄
    rw [mul_zero] at h₅ h₆
    rw [h₃,h₄,h₅,h₆]
    exact hi
  let f := fun v : Bundle => M₀ (unpack v.1) v.2.1 (v.2.2.1*v.2.2.2.1) (v.2.2.1^2*v.2.2.2.2)
  let g := fun v : Bundle => M₁ (unpack v.1) v.2.1 (v.2.2.1*v.2.2.2.1) (v.2.2.1^2*v.2.2.2.2)
  have he := fine_lim (K := f) (D := g)
    (by simp only [f,M₀,Q,LogSlope.rise,P,m₁,unpack]; fun_prop (disch := norm_num [ha]))
    (by simp only [g,M₁,M₀,Qs,Q,LogSlope.rise,P,m₁,Infinity.P',unpack]; fun_prop (disch := norm_num [ha]))
    (by norm_num [f,M₀,Q,m₁,unpack]) (by norm_num [g,M₁,M₀,Qs,Q,m₁,unpack])
    (hp.prodMk_nhds h₁) (hp.prodMk_nhds h₂) hb ht (hd _)
  filter_upwards [he] with i hi
  simpa only [f,g,mul_one,mul_zero] using! hi

end DH5.Guide
end
