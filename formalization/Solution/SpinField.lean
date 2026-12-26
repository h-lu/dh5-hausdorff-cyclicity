module

public import Solution.RadialOrder

/-! ### Differentiating the family of rotated velocities -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def spin (X : QuadField) (σ t : ℝ) := rotate X (σ*t)

theorem spin_zero (X : QuadField) (σ : ℝ) : spin X σ 0 = X := by simp [spin]

theorem spin_cont (X : QuadField) (σ : ℝ) : Continuous (spin X σ) :=
  rotate_cont.comp (continuous_const.prodMk (continuous_const.mul continuous_id))

theorem spin_smooth (X : QuadField) (σ t : ℝ) : ContDiffAt ℝ 2 (spin X σ) t := by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => Real.cos (σ*t)) t := by fun_prop
  have hs : ContDiffAt ℝ 2 (fun t : ℝ => Real.sin (σ*t)) t := by fun_prop
  have hh : ContDiffAt ℝ 2 (fun t => QuadField.toFinCLE (spin X σ t)) t := by
    rw [contDiffAt_pi]
    intro i
    have go (a b : ℝ) := (hc.mul (contDiffAt_const (c := a))).sub (hs.mul (contDiffAt_const (c := b)))
    have go' (a b : ℝ) := (hs.mul (contDiffAt_const (c := a))).add (hc.mul (contDiffAt_const (c := b)))
    fin_cases i
    · exact go X.p00 X.q00
    · exact go X.p10 X.q10
    · exact go X.p01 X.q01
    · exact go X.p20 X.q20
    · exact go X.p11 X.q11
    · exact go X.p02 X.q02
    · exact go' X.p00 X.q00
    · exact go' X.p10 X.q10
    · exact go' X.p01 X.q01
    · exact go' X.p20 X.q20
    · exact go' X.p11 X.q11
    · exact go' X.p02 X.q02
  simpa only [comp_def,ContinuousLinearEquiv.symm_apply_apply] using
    QuadField.toFinCLE.symm.contDiff.contDiffAt.comp t hh

def quarter (v : Point) : Point := (-v.2,v.1)

theorem d_fst {f : ℝ → Point} {p : Point} {t : ℝ} (h : HasDerivAt f p t) :
    HasDerivAt (fun s => (f s).1) p.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem d_snd {f : ℝ → Point} {p : Point} {t : ℝ} (h : HasDerivAt f p t) :
    HasDerivAt (fun s => (f s).2) p.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem d_det {f g : ℝ → Point} {p q : Point} {t : ℝ} (h : HasDerivAt f p t)
    (k : HasDerivAt g q t) :
    HasDerivAt (fun s => det2 (f s) (g s)) (det2 p (g t) + det2 (f t) q) t := by
  convert ((d_fst h).mul (d_snd k)).sub ((d_snd h).mul (d_fst k)) using 1
  · rfl
  unfold det2; ring

theorem d_spin {f : ℝ → Point} {p : Point} {t σ : ℝ} {X : QuadField} (h : HasDerivAt f p t) :
    HasDerivAt (fun s => (spin X σ s).eval (f s))
      ((spin X σ t).fderivCLM (f t) p + σ • quarter ((spin X σ t).eval (f t))) t := by
  have hc := ((hasDerivAt_id' t).const_mul σ).cos
  have hs := ((hasDerivAt_id' t).const_mul σ).sin
  have hf := (X.hasFDerivAt_eval _).comp_hasDerivAt t h
  simp only [spin,rotate_eval,rotate_deriv]
  convert ((hc.mul (d_fst hf)).sub (hs.mul (d_snd hf))).prodMk
    ((hs.mul (d_fst hf)).add (hc.mul (d_snd hf))) using 1
  · rfl
  ext <;> dsimp [turnVec,quarter] <;> ring

end DH5
end
