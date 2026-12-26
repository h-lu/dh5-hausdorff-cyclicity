module

public import Solution.ShotField

/-! ### Recovering periodic images with an interior mark from positive travel times -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def Moves (X : QuadField) (p r : Point) : Prop := ∃ d, Travel X p r d

def Above (p : Point) := p.1 = 0 ∧ 1 < p.2
def Below (p : Point) := p.1 = 0 ∧ p.2 < 1

variable {X : QuadField} {p r s : Point}

theorem Moves.trans (h : Moves X p r) (k : Moves X r s) : Moves X p s := by
  obtain ⟨_,hh⟩ := h
  obtain ⟨_,hk⟩ := k
  exact ⟨_,hh.trans hk⟩

theorem opposite {C : Orbit} (h : IsPeriodicOrbit X C)
    (hr : r ∈ C) (hu : Above r) (hs : s ∈ C) (hd : Below s) : inside C m₀ := by
  obtain ⟨_,ht,_,hi,_⟩ := periodic_disk X C h
  have hn : r ≠ s := fun he => (hd.2.trans hu.2).ne (congrArg Prod.snd he.symm)
  have hp : 0 < r.2-s.2 := sub_pos.mpr (hd.2.trans hu.2)
  have hh := ht (show r ∈ disk C from .inl hr) (.inl hs) hn
    (div_pos (sub_pos.mpr hd.2) hp) (div_pos (sub_pos.mpr hu.2) hp)
    (by field_simp; ring)
  rw [hi,show ((1-s.2)/(r.2-s.2)) • r+((r.2-1)/(r.2-s.2)) • s = m₀ by
    ext <;> simp [m₀,hu.1,hd.1]; field_simp; ring] at hh
  exact hh

theorem Moves.close (h : Moves X p r) (k : Moves X r s) (g : Moves X s p)
    (hu : Above r) (hd : Below s) : ∃ C, marked X m₀ C ∧ p ∈ C := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  obtain ⟨z,hz⟩ := g
  have hx' := hx.1
  have hy' := hy.1
  have hz' := hz.1
  have hs := hx.trans hy
  obtain ⟨ht,u,hm,h₀,h₁⟩ := hs.trans hz
  have hv {e : ℝ} {q : Point} (h : Travel X p q e) (he : e ≤ x+y+z) : u e = q := by
    obtain ⟨h,v,hv,hv₀,hv₁⟩ := h
    exact (hm.unique hv (h₀.trans hv₀.symm) ⟨h.le,he⟩ (right_mem_Icc.mpr h.le)).trans hv₁
  have hr := hv hx (by linarith)
  have hh := hv hs (by linarith)
  let C := u '' Icc 0 (x+y+z)
  have hc : IsPeriodicOrbit X C := by
    apply isPeriodicOrbit_of_closed_integral_curve ht
      (fun t hi => (hm t hi).hasDerivWithinAt) (h₁.trans h₀.symm)
    by_cases he : u x = u 0
    · refine ⟨x+y,⟨by linarith,by linarith⟩,fun he' => ?_⟩
      have hn := hh.symm.trans (he'.trans (he.symm.trans hr))
      exact (hd.2.trans hu.2).ne (congrArg Prod.snd hn)
    exact ⟨x,⟨by linarith,by linarith⟩,he⟩
  exact ⟨C,⟨hc,opposite hc ⟨x,⟨hx'.le,by linarith⟩,hr⟩ hu
    ⟨x+y,⟨by linarith,by linarith⟩,hh⟩ hd⟩,0,left_mem_Icc.mpr ht.le,h₀⟩

theorem move {a b : ℝ} {τ : ℝ → ℝ} {A : ℝ → Point} (hc : ContinuousOn τ (uIcc a b))
    (hp : ∀ t ∈ uIcc a b, 0 < (b-a)*τ t)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt A (τ t • X.eval (A t)) t) :
    Moves X (A a) (A b) := by
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (show ContinuousOn (fun t => (b-a)*τ t) (uIcc a b) from continuousOn_const.mul hc)
  obtain ⟨d,_,hh⟩ := travel_clock hc hp (K := K) (fun t ht =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hK t ht)) hd
  exact ⟨d,hh⟩

theorem Law.lift (L : Law) {q : Param} {ε β t σ X' Y' W' : ℝ} (h : Law.Models q ε β)
    {x y w : ℝ → ℝ} (hx : HasDerivAt x X' t) (hy : HasDerivAt y Y' t)
    (hw : HasDerivAt w W' t) (hn : w t ≠ 0)
    (h₁ : X'*w t-x t*W' = σ*L.U q (x t) (y t) (w t))
    (h₂ : Y'*w t-y t*W' = σ*L.V q (x t) (y t) (w t)) :
    HasDerivAt (fun z => point ε (x z) (y z) (w z))
      ((σ / Real.cos β) • (L.X ε β q.1).eval (point ε (x t) (y t) (w t))) t := by
  have hp := h.forward
  have he := h.pos
  rw [L.eval h _ _ hn]
  convert! (hx.fun_div (hw.const_mul ε) (mul_ne_zero he.ne' hn)).prodMk
    ((hy.fun_div hw hn).const_add (1:ℝ)) using 1
  ext <;> dsimp <;> field_simp
  · linear_combination -h₁
  · linear_combination -h₂

end DH5.Three
end
