module

public import Solution.FocusBounds
public import Solution.Coefficients

/-! ### The anisotropic stretch and the sequence statement of Section 2.2 -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

namespace Focus

def params (ε s a b c d : ℝ) : Params :=
  ⟨ε, a/(s*ε^2), b/(s*ε), d/s, -(c*ε)/s⟩

def stretch {ε s : ℝ} (he : ε ≠ 0) (hs : s ≠ 0) : Point ≃ₗ[ℝ] Point :=
  diagonal (s*ε)⁻¹ s⁻¹ (inv_ne_zero (mul_ne_zero hs he)) (inv_ne_zero hs)

theorem stretch_eq {ε s : ℝ} (he : ε ≠ 0) (hs : s ≠ 0) (a b c d : ℝ) (z : Point) :
    (model ε s a b c d).eval (stretch he hs z) =
      stretch he hs ((normalField (params ε s a b c d)).eval z) := by
  simp only [stretch,diagonal_apply]
  ext <;> dsimp [QuadField.eval,model,normalField,params] <;> field_simp <;> ring

def Bounds (p : Params) : Prop :=
  |p.a₀| * p.ε ≤ 10 ∧ |p.a₁| ≤ 10 ∧ |p.a₂| ≤ 10*p.ε ∧ |p.δ| ≤ 10*p.ε^2

theorem bounded {ε s a b c d : ℝ} (ht : Tests ε s a b c d)
    (hε : 0 < ε) (he : ε < 1/24) : Bounds (params ε s a b c d) := by
  have hs := radial_bound ht he
  have hsp : 0 < |s| := by linarith
  obtain ⟨ha,hb,hc,hd⟩ := tests_bounds ht
  have hl : ε ≤ 10 * ε * |s| := by nlinarith
  have hu : 5 * ε ≤ 10 * (|s| * ε) := by nlinarith
  simp only [Bounds,params,abs_div,abs_mul,abs_neg,abs_pow,abs_of_pos hε]
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (ha.trans hl) hε.le).trans_eq (by ring)
  · exact (div_le_iff₀ (by positivity)).mpr (hb.trans hu)
  · rw [div_le_iff₀ hsp]
    exact (hd.trans hu).trans_eq (by ring)
  · rw [div_le_iff₀ hsp]
    exact (mul_le_mul_of_nonneg_right (hc.trans hl) hε.le).trans_eq (by ring)

theorem single_field {X : QuadField} {l ε : ℝ} {m : Point}
    (hl : 0 < l) (hs : spectrum X m l ε) (hC : ∃ C, marked X m C) (he : ε < 1/24) :
    ∃ (p : Params) (L : Point ≃ₗ[ℝ] Point), p.ε = ε ∧ Bounds p ∧
      ∀ z, X.eval (m + L z) = l • L ((normalField p).eval z) := by
  have hε := hs.2.2.1
  obtain ⟨C,hC⟩ := hC
  obtain ⟨B,s,a,b,c,d,hB⟩ := adapted hs
  obtain ⟨R,hR,ht⟩ := to_tests (marked_pull hl hB hC) hε
  have hs' : R*s ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) (radial_bound ht he))
  let A := stretch hε.ne' hs'
  let D := diagonal R R hR.ne' hR.ne'
  refine ⟨params ε (R*s) (R*a) (R*b) (R*c) (R*d), (A.trans D).trans B, rfl,
    bounded ht hε he,fun z => ?_⟩
  have hD (z : Point) : D z = R • z := by rw [diagonal_apply]; rfl
  simp only [LinearEquiv.trans_apply,hB,hD,rescale,A,stretch_eq]

end Focus

/-- Uniform coefficient estimates hold on the tail independently of conditioning. -/
theorem focus_normalization : FocusNormalization := by
  intro X m l ε h hε
  have hp (n : ℕ) : 0 < ε n := (h n).2.1.2.2.1
  have hex (n : ℕ) :
      ∃ (p : Params) (B : Point ≃ₗ[ℝ] Point), p.ε = ε n ∧
        (ε n < 1/24 → Focus.Bounds p ∧
          ∀ z, (X n).eval (m n + B z) = l n • B ((normalField p).eval z)) := by
    by_cases he : ε n < 1/24
    · obtain ⟨p,B,hp,hb⟩ := Focus.single_field (h n).1 (h n).2.1 (h n).2.2 he
      exact ⟨p,B,hp,fun _ => hb⟩
    exact ⟨⟨ε n,0,0,0,0⟩,LinearEquiv.refl ℝ Point,rfl,fun hn => (he hn).elim⟩
  choose p B he hb using hex
  have ht : ∀ᶠ n in atTop, ε n < 1/24 := hε.eventually (gt_mem_nhds (by norm_num))
  have hn : normalized p := by
    refine ⟨fun n => by rw [he]; exact hp n,
      hε.congr (fun n => (he n).symm),10,by norm_num,?_⟩
    exact ht.mono fun n h' => (hb n h').1
  exact ⟨p,B,hn,hn.before,ht.mono fun n h' => ⟨he n,(hb n h').2⟩⟩

end DH5
end
