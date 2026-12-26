module

public import Solution.Chart

/-! ### Curvature at a parallel direction -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

theorem form_deriv (n : Point) {γ : ℝ → Point} {t : ℝ} {v : Point}
    (hd : HasDerivAt γ v t) :
    HasDerivAt (fun r => form n (γ r)) (form n v) t := by
  have hx : HasDerivAt (fun r => (γ r).1) v.1 t := hd.fst
  have hy : HasDerivAt (fun r => (γ r).2) v.2 t := hd.snd
  exact (hx.const_mul n.1).add (hy.const_mul n.2)

theorem Support.accel {X : QuadField} {C : Orbit} {z n : Point}
    (hn : Support X C 0 z n) (h : IsPeriodicOrbit X C) :
    form n (X.fderivCLM z (X.eval z)) ≤ 0 := by
  obtain ⟨γ,T,_,hγ,_,rfl,_⟩ := h
  obtain ⟨t,rfl⟩ := hn.hit
  have hm : IsLocalMax (fun r => form n (γ r)) t := by
    refine Eventually.of_forall fun r => ?_
    have h₁ := hn.below _ (Or.inl (mem_range_self r))
    have h₂ := hn.level
    rw [sub_zero] at h₁ h₂
    exact h₁.trans_eq h₂.symm
  have hd (r : ℝ) := form_deriv n (hγ r)
  have hdd := form_deriv n ((X.hasFDerivAt_eval _).comp_hasDerivAt t (hγ t))
  have he : deriv (fun r => form n (γ r)) = fun r => form n (X.eval (γ r)) :=
    funext fun r => (hd r).deriv
  rw [← hdd.deriv]
  change deriv (fun r => form n (X.eval (γ r))) t ≤ 0
  rw [← he]
  by_contra! h
  have h' := FourCycles.Peaks.at_min (hd t).continuousAt.neg hm.neg (by simpa using h.ne')
  exact h.not_ge (by simpa using h'.le)

namespace Chart

def curv (p : Params) (s u : ℝ) : ℝ :=
  (1+s)*((u+s)*m₁ p s + (-p.ε^2*u+1-2*p.δ*s)*(1+s)) -
  m₁ p s*((u+2*p.a₀+p.a₁*s)*m₁ p s + (u+p.a₁+2*(1+p.a₂)*s)*(1+s))

variable {p : Params} {C : Orbit} {s u : ℝ} {n : Point}

theorem Hit.parallel (hs : Hit C s u) (h : marked (normalField p) 0 C)
    (hn : Support (normalField p) C 0 (point s u) n) (he : H p s = 0) :
    n.2 * M p s = -(u*m₁ p s) := by
  rw [H_eq p s u] at he
  have hd := left_ne_zero_of_mul (hs.sign h).ne'
  apply mul_right_cancel₀ hd
  linear_combination M p s * hs.ode hn - u * he

theorem curv_eq (p : Params) (s : ℝ) (hu : u ≠ 0) :
    curv p s u = u * form (1+s,-m₁ p s)
      ((normalField p).fderivCLM (point s u) (m₁ p s,1+s)) := by
  rw [QuadField.fderivCLM_apply]
  dsimp [form,point,normalField,curv]
  field_simp
  ring

theorem curv_nonpos (h : marked (normalField p) 0 C) (he : H p s = 0) :
    curv p s (U C s) ≤ 0 := by
  let u := U C s
  have hu : 0 < u := pos_U h.2 s
  have hm := M_pos p s
  have hd : 0 < den p s u := den_U h s
  have hh : Hit C s u := hit_U h.2 s
  obtain ⟨n,hn⟩ := support_exists h hh.2
  have hp := hh.parallel h hn he
  have hn' : n = (u/M p s) • (1+s,-m₁ p s) := by
    ext <;> dsimp <;> field_simp
    · unfold M at *
      unfold m₁ at *
      linear_combination (1+p.ε^2*s^2) * hh.support_level hn - s * hp
    · linear_combination hp
  have hv : (normalField p).eval (point s u) =
      (den p s u / (M p s * u^2)) • (m₁ p s,1+s) := by
    rw [H_eq p s u] at he
    rw [eval p s hu.ne']
    ext <;> dsimp <;> field_simp
    · linear_combination he
    · unfold den M m₁ at *
      linear_combination s * he
  have hk := hn.accel h.1
  rw [hv,map_smul,hn',form_scale,form_smul] at hk
  change curv p s u ≤ 0
  rw [curv_eq p s hu.ne']
  exact mul_nonpos_of_nonneg_of_nonpos hu.le (nonpos_of_mul_nonpos_right
    (nonpos_of_mul_nonpos_right hk (by positivity)) (by positivity))

end Chart
end DH5
end
