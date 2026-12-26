module

public import Solution.LineTests

/-! ### Physical rotation and convergence of the spectral data -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def turnVec (θ : ℝ) (v : Point) : Point :=
  (Real.cos θ*v.1-Real.sin θ*v.2,Real.sin θ*v.1+Real.cos θ*v.2)

@[simp] theorem rotate_zero (X : QuadField) : rotate X 0 = X := by simp [rotate]
@[simp] theorem turnVec_zero (θ : ℝ) : turnVec θ 0 = 0 := by simp [turnVec]

theorem rotate_eval (X : QuadField) (θ : ℝ) (v : Point) :
    (rotate X θ).eval v = turnVec θ (X.eval v) := by
  ext <;> dsimp [QuadField.eval,rotate,turnVec] <;> ring

theorem rotate_deriv (X : QuadField) (θ : ℝ) (m v : Point) :
    (rotate X θ).fderivCLM m v = turnVec θ (X.fderivCLM m v) := by
  ext <;> dsimp [QuadField.fderivCLM_apply,rotate,turnVec] <;> ring

theorem rotate_quad (X : QuadField) (θ : ℝ) (v : Point) :
    quad (rotate X θ) v = turnVec θ (quad X v) := by
  ext <;> dsimp [quad,rotate,turnVec] <;> ring

theorem localZero.rotate {X : QuadField} {m : Point} (h : localZero X m) (θ : ℝ) :
    localZero (DH5.rotate X θ) m := ⟨by rw [rotate_eval,h.1,turnVec_zero],h.2⟩

theorem rotate_cont : Continuous (fun p : QuadField × ℝ => rotate p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_field
  intro i
  have h (i : Fin 12) := (continuous_coef i).comp
    (continuous_fst (X := QuadField) (Y := ℝ))
  have go (i j : Fin 12) :=
    (((Real.continuous_cos.comp continuous_snd).mul (h i)).sub ((Real.continuous_sin.comp continuous_snd).mul (h j))).continuousAt (x := p)
  have go' (i j : Fin 12) :=
    (((Real.continuous_sin.comp continuous_snd).mul (h i)).add ((Real.continuous_cos.comp continuous_snd).mul (h j))).continuousAt (x := p)
  fin_cases i
  · exact go 0 6
  · exact go 1 7
  · exact go 2 8
  · exact go 3 9
  · exact go 4 10
  · exact go 5 11
  · exact go' 0 6
  · exact go' 1 7
  · exact go' 2 8
  · exact go' 3 9
  · exact go' 4 10
  · exact go' 5 11

theorem ratio_tends {α : Type*} {l : Filter α} {X : α → QuadField} {m : α → Point}
    (hx : Tendsto X l (𝓝 base)) (hm : Tendsto m l (𝓝 m₀)) :
    Tendsto (fun i => ratio (X i) (m i)) l (𝓝 0) := by
  have hd := hx.prodMk_nhds hm
  have ht := (tr_cont.tendsto _).comp hd
  have hj := (jac_cont.tendsto _).comp hd
  norm_num only [Function.comp_def,tr_base,jac_base] at ht hj
  simpa [ratio,show (4:ℝ)-2^2=0 by norm_num] using! (((hj.const_mul 4).sub (ht.pow 2)).sqrt.div ht.abs (by norm_num))

theorem mark_limit {α : Type*} {l : Filter α} {X : α → QuadField} {m : α → Point}
    (hx : Tendsto X l (𝓝 base)) (hm : ∀ᶠ i in l, localZero (X i) (m i)) :
    Tendsto m l (𝓝 m₀) ∧ ∀ᶠ i in l, source (X i) (m i) := by
  obtain ⟨M,hM,ha,hs⟩ := source_continuation
  have h := (hx.eventually hs).and hm
  have ht := ha.continuousAt.tendsto.comp hx
  rw [hM] at ht
  exact ⟨ht.congr' (h.mono fun _ hi => (hi.1.unique hi.2).symm),
    h.mono fun _ hi => by rw [hi.1.unique hi.2]; exact hi.1⟩

theorem marked.discr {X : QuadField} {C : Orbit} {m : Point}
    (h : marked X m C) (hz : X.eval m = 0) : (tr X m)^2 < 4*jac X m := by
  obtain ⟨_,_,_,_,z,_,_,hu,hd,_⟩ := periodic_disk X C h.1
  rwa [hu m h.2 hz]

end DH5
end
