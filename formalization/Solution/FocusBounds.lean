module

public import Solution.FocusFrame

/-!
### Uniform estimates after rescaling the closest point to unit distance

The angular inequality on the closed unit ball controls the nonradial
coefficients by testing the axes and two diagonals. The vanishing of
the radial velocity at the closest point keeps the remaining coefficient
away from zero.
-/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

theorem marked_rotation {X : QuadField} {m : Point} {C : Orbit}
    (h : marked X m C) (he : X.eval m = 0) {p : Point} (hp : p ∈ disk C) (hne : p ≠ m) :
    0 < (asField X).Y.dx m * det2 (p-m) (X.eval p) := by
  obtain ⟨γ,rfl⟩ := exists_loop h.1
  obtain ⟨B,hB⟩ := FourCycles.radial_frame (asField X)
  rw [Disk.eq_chords γ hB] at hp
  rw [← eval_asField] at he ⊢
  exact B.chords_angular hB γ h.2 he hp hne

theorem marked_rotation_zero {X : QuadField} {C : Orbit} (h : marked X 0 C)
    (he : X.eval 0 = 0) (hx : 0 < X.q10) {p : Point} (hp : p ∈ disk C) (hne : p ≠ 0) :
    0 < det2 p (X.eval p) := by
  have hh := marked_rotation h he hp hne
  simp only [sub_zero,asField,FourCycles.Poly.dx,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_add]
    at hh
  exact pos_of_mul_pos_right hh hx.le

namespace Focus

variable {ε s a b c d : ℝ}

theorem rescale (ε s a b c d R : ℝ) (z : Point) :
    (model ε s a b c d).eval (R • z) =
      R • (model ε (R*s) (R*a) (R*b) (R*c) (R*d)).eval z := by
  ext <;> dsimp [model,QuadField.eval] <;> ring

def Tests (ε s a b c d : ℝ) : Prop :=
  (∀ w, sizeSq w ≤ 1 → w ≠ 0 → 0 < det2 w ((model ε s a b c d).eval w)) ∧
  ∃ u : Point, sizeSq u = 1 ∧ u.1 * ((model ε s a b c d).eval u).1 +
    u.2 * ((model ε s a b c d).eval u).2 = 0

theorem to_tests {C : Orbit} (h : marked (model ε s a b c d) 0 C) (hε : 0 < ε) :
    ∃ R > 0, Tests ε (R*s) (R*a) (R*b) (R*c) (R*d) := by
  obtain ⟨z,hz,hpos,hvel,hball⟩ := nearest h
  let R := Real.sqrt (sizeSq z)
  have hR : 0 < R := Real.sqrt_pos.2 hpos
  have hs : R^2 = sizeSq z := Real.sq_sqrt hpos.le
  refine ⟨R,hR,?_,?_⟩
  · intro w hw hn
    have hw' := hball (R • w) (by
      rw [sizeSq_smul,hs]
      exact mul_le_of_le_one_right hpos.le hw)
    have hh := marked_rotation_zero h (by simp [model,QuadField.eval]) hε hw'
      (smul_ne_zero hR.ne' hn)
    rw [rescale] at hh
    have he (v : Point) : det2 (R • w) (R • v) = R^2 * det2 w v := by dsimp [det2]; ring
    rw [he] at hh
    exact pos_of_mul_pos_right hh (sq_nonneg _)
  · let u := R⁻¹ • z
    have hu : R • u = z := smul_inv_smul₀ hR.ne' z
    refine ⟨u,by rw [sizeSq_smul,inv_pow,hs,inv_mul_cancel₀ hpos.ne'],?_⟩
    rw [← hu,rescale] at hvel
    dsimp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hvel
    apply (mul_eq_zero.mp (show R^2 * (_ + _) = 0 from ?_)).resolve_left (sq_pos_of_pos hR).ne'
    linarith only [hvel]

theorem angular (p : Point) :
    det2 p ((model ε s a b c d).eval p) =
      ε * sizeSq p + a*p.1^3 + b*p.1^2*p.2 + d*p.1*p.2^2 - c*p.2^3 := by
  dsimp [det2,model,sizeSq,QuadField.eval]; ring

theorem tests_bounds (ht : Tests ε s a b c d) :
    |a| ≤ ε ∧ |b| ≤ 5*ε ∧ |c| ≤ ε ∧ |d| ≤ 5*ε := by
  have go (x y : ℝ) (h : x^2 + y^2 ≤ 1) (hn : (x,y) ≠ (0:Point)) :
      0 < ε*(x^2+y^2) + a*x^3 + b*x^2*y + d*x*y^2 - c*y^3 := by
    have h₀ := ht.1 (x,y) h hn
    rw [angular] at h₀
    exact h₀
  have ha := go 1 0 (by norm_num) (by simp)
  have ha' := go (-1) 0 (by norm_num) (by norm_num)
  have hc := go 0 1 (by norm_num) (by simp)
  have hc' := go 0 (-1) (by norm_num) (by norm_num)
  have hp := go (1/2) (1/2) (by norm_num) (by norm_num)
  have hq := go (1/2) (-1/2) (by norm_num) (by norm_num)
  have hr := go (-1/2) (1/2) (by norm_num) (by norm_num)
  have hu := go (-1/2) (-1/2) (by norm_num) (by norm_num)
  rw [abs_le,abs_le,abs_le,abs_le]
  constructor
  · constructor <;> linarith only [ha,ha']
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hp,hr,hc']
  · linarith only [hq,hu,hc]
  · linarith only [hc']
  · linarith only [hc]
  · linarith only [hp,hq,ha']
  · linarith only [hr,hu,ha]

theorem radial_bound (ht : Tests ε s a b c d) (hε : ε < 1/24) : 1/2 ≤ |s| := by
  obtain ⟨ha,hb,hc,hd⟩ := tests_bounds ht
  obtain ⟨⟨x,y⟩,hxy,hv⟩ := ht.2
  change x^2+y^2 = 1 at hxy
  dsimp [model,QuadField.eval] at hv
  have he : 1 + s*y + a*x^2*y + b*x*y^2 + c*x*y^2 + d*y^3 = 0 := by
    linear_combination hv - (1 + s*y)*hxy
  have hx : |x| ≤ 1 := by nlinarith [sq_abs x, sq_nonneg y]
  have hy : |y| ≤ 1 := by nlinarith [sq_abs y, sq_nonneg x]
  have h₁ : |x^2*y| ≤ 1 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _) hy).trans (pow_le_one₀ (abs_nonneg _) hx)
  have h₂ : |x*y^2| ≤ 1 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hx).trans (pow_le_one₀ (abs_nonneg _) hy)
  have h₃ : |y^3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hy
  have est (w z : ℝ) (hz : |z| ≤ 1) : -|w| ≤ w*z := by
    have he' : |w*z| ≤ |w| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg w) hz
    exact (abs_le.mp he').1
  linarith only [est s y hy,est a _ h₁,est b _ h₂,est c _ h₂,est d _ h₃,he,ha,hb,hc,hd,hε]
end Focus
end DH5
end
