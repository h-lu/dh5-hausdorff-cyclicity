module

public import Solution.LineCoords

/-! ### Positivity on the side of the marked point -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

theorem periodic_barrier {x y f : ℝ → ℝ} {T : ℝ}
    (hx : Continuous x) (hd : ∀ t, HasDerivAt y (x t*y t+f t) t)
    (hT : 0 < T) (hy : Function.Periodic y T) (hp : ∃ s, 0 < y s)
    (hf : (∀ t, 0 ≤ f t) ∨ (∀ t, f t ≤ 0)) : ∀ t, 0 < y t := by
  let b (t : ℝ) := Real.exp (-(∫ r in (0:ℝ)..t, x r))
  have hb (t) : 0 < b t := Real.exp_pos _
  have hder (t) : HasDerivAt (fun r => b r*y r) (b t*f t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 t)
      (hx.stronglyMeasurableAtFilter _ _) hx.continuousAt
    convert! hi.neg.exp.mul (hd t) using 1
    dsimp [b]
    ring
  obtain ⟨s,hs⟩ := hp
  intro t
  refine pos_of_mul_pos_right (a := b t) ?_ (hb t).le
  rcases hf with hf|hf
  · have hm := monotone_of_hasDerivAt_nonneg hder (fun r => mul_nonneg (hb r).le (hf r))
    obtain ⟨r,hr,he⟩ := hy.exists_mem_Ioc hT s (t-T)
    rw [sub_add_cancel] at hr
    exact (mul_pos (hb r) (he ▸ hs)).trans_le (hm hr.2)
  have hm := antitone_of_hasDerivAt_nonpos hder (fun r => mul_nonpos_of_nonneg_of_nonpos
    (hb r).le (hf r))
  obtain ⟨r,hr,he⟩ := hy.exists_mem_Ico hT s t
  exact (mul_pos (hb r) (he ▸ hs)).trans_le (hm hr.1)

namespace Line
variable {p : Params} {c : ℝ} {C : Orbit}

theorem barrier (hc : marked (normalField p) 0 C) (hd : D p c ≠ 0)
    (he : G p c = 0 ∨ L p c = 0) {v : Point} (hv : v ∈ C) : 0 < y p c v := by
  obtain ⟨γ,T,hT,hγ,ht,rfl,_⟩ := hc.1
  obtain ⟨t,rfl⟩ := hv
  let f := fun t => h p c+(D p c/M p c)*G p c*(γ t).1^2
  have hx : Continuous (fun t => x p c (γ t)) := by
    have hγ' := continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
    unfold x Z; fun_prop
  have h₁ (s) : HasDerivAt (fun r => y p c (γ r)) (x p c (γ s)*y p c (γ s) + f s) s := by
    rw [show x p c (γ s)*y p c (γ s) + f s = dy p c (γ s) by
      rw [dy_eq hd,add_assoc]]
    exact (deriv_linear (c := c) (hγ s)).2
  apply periodic_barrier hx h₁ hT (fun r => congrArg _ (ht r)) _ _ t
  · obtain ⟨r,_,s,hs⟩ := ray_hit hc.2 (v := (1,c)) (by simp)
    exact ⟨s,by rw [hs]; simp [y,Z,mul_comm]⟩
  rcases he with hg|hl
  · simpa [f,hg] using le_total 0 (h p c)
  have hh : h p c = 0 := by rw [h,hl,zero_div]
  simp only [f,hh,zero_add]
  rcases le_total 0 (D p c/M p c*G p c) with h'|h'
  · exact Or.inl fun t => mul_nonneg h' (sq_nonneg _)
  exact Or.inr fun t => mul_nonpos_of_nonpos_of_nonneg h' (sq_nonneg _)

theorem barrier_disk (hc : marked (normalField p) 0 C) (hd : D p c ≠ 0)
    (he : G p c = 0 ∨ L p c = 0) {v : Point} (hv : v ∈ disk C) : 0 < y p c v := by
  rcases hv with hv|hv
  · exact barrier hc hd he hv
  obtain ⟨r,_,hr⟩ := ray_hit hv (v := (1,c)) (by simp)
  have heq : y p c (v+r⁻¹ • ((1:ℝ),c)) = y p c v := by dsimp [y,Z]; ring
  rw [← heq]
  exact barrier hc hd he hr

theorem chart_barrier {s u : ℝ} (hc : marked (normalField p) 0 C) (hd : D p c ≠ 0)
    (he : G p c = 0 ∨ L p c = 0) (hu : Chart.Hit C s u) :
    0 < u * (u+D p c*(s-c)/M p c) := by
  have ha := barrier hc hd he hu.2
  have hb := mul_pos (sq_pos_of_ne_zero hu.1) ha
  convert hb using 1
  have := hu.1
  have := Chart.M_pos p c
  dsimp [y,Z,Chart.point]
  field_simp

end Line
end DH5
end
