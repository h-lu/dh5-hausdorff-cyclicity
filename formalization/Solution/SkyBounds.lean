module

public import Solution.SkyJet
public import Solution.BottomJet

/-! ### A lower barrier through the almost double direction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Sky

theorem rise {a b : ℝ} {u v : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt u (v s) s) {m : ℝ}
    (hm : ∀ s ∈ Icc a b, m ≤ v s) : (b-a)*m ≤ u b-u a := by
  have ht : (fun s => u s-s*m) a ≤ (fun s => u s-s*m) b := by
    apply inc_of_deriv (f := fun s => v s-m) hab
    · rw [uIcc_of_le hab]
      exact fun s hs => (hd s hs).sub (by simpa using! (hasDerivAt_id' s).mul_const m)
    rw [uIcc_of_le hab]
    exact fun s hs => sub_nonneg.mpr (hm _ hs)
  linarith only [ht]

theorem guard {u : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hc : Continuous u)
    (hm : m ≤ u a) (hd : ∀ s ∈ Ico a b, u s = m → ∃ d, HasDerivAt u d s ∧ 0 < d) :
    m ≤ u b := by
  have ht : Icc a b ⊆ {s | m ≤ u s} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · exact (isClosed_le continuous_const hc).inter isClosed_Icc
    · exact hm
    rintro t ⟨hl,ht⟩
    rcases (show m ≤ u t from hl).eq_or_lt with he|he
    · obtain ⟨d,hh,hp⟩ := hd t ht he.symm
      exact (after_pos hh hp).mono fun _ hi => (he.trans_lt hi).le
    exact ((hc.continuousWithinAt (s := Ioi t)).tendsto.eventually_const_lt he).mono
      fun _ h => h.le
  exact ht (right_mem_Icc.mpr hab)

structure Zone (p : Params) (c : ℝ) (Γ : Orbit) (M δ : ℝ) : Prop where
  root : GSimple p c
  mark : marked (normalField p) 0 Γ
  width : 4 ≤ M
  pos : 0 < δ
  small : δ ≤ 1/256
  loc : center p c ∈ Icc (-5/4:ℝ) (-3/4)
  coeff : k p c ∈ Icc (1/2:ℝ) 2
  close : |h p c| ≤ 1/4
  near : ∀ s ∈ Icc (-M) M, |lin p c s-quad p c s| ≤ δ^4/4
  initial : 256*δ ≤ Real.exp (graph p c Γ (-M))

namespace Zone

variable {p : Params} {c M δ s : ℝ} {Γ : Orbit} (e : Zone p c Γ M δ)
include e

theorem left (hs : s ≤ -1/2) (r : ℝ) :
    Real.exp r/2 ≤ num p c s r := by
  unfold num
  linarith only [hs,(abs_le.mp e.close).2,mul_le_mul_of_nonneg_right hs (Real.exp_pos r).le]

theorem up {a b : ℝ} (hab : a ≤ b) (hb : b ≤ -1/2) :
    graph p c Γ a ≤ graph p c Γ b := by
  apply inc_of_deriv hab (fun s _ => ode e.root e.mark s)
  rw [uIcc_of_le hab]
  intro s hs
  exact div_nonneg ((half_pos (Real.exp_pos _)).le.trans (e.left (hs.2.trans hb) _))
    (speed e.root _ _).le

theorem bound (s : ℝ) : (s-center p c)^2/2 ≤ quad p c s := by
  rw [complete e.root]
  have hh := div_pos (strict e.root) (mul_pos (by norm_num : (0:ℝ)<4) (Sky.pos e.root))
  linarith only [hh,mul_le_mul_of_nonneg_right e.coeff.1 (sq_nonneg (s-center p c))]

theorem growth (hs : s ∈ Icc (-M) (-1/2))
    (hv : Real.exp (graph p c Γ (-M)) * (δ^4/4) ≤
      Real.exp (graph p c Γ s) * quad p c s ^ 2) :
    16*δ ≤ F p c s (graph p c Γ s)*quad p c s := by
  let r := graph p c Γ s
  have hq := positive e.root s
  have hδ := e.pos
  have hu := e.initial.trans (Real.exp_le_exp.mpr (e.up hs.1 hs.2))
  have hl := (abs_le.mp (e.near s ⟨hs.1,hs.2.trans (by linarith only [e.width])⟩)).2
  have hh : 256*δ*(δ^4/4) ≤ Real.exp r*quad p c s := by
    rcases le_total (quad p c s) 1 with hm|hm
    · exact (mul_le_mul_of_nonneg_right e.initial (by positivity)).trans
        (hv.trans (mul_le_mul_of_nonneg_left (sq_le hq.le hm) (Real.exp_pos _).le))
    exact mul_le_mul hu ((by nlinarith only [pow_le_pow_left₀ hδ.le e.small 4] : δ^4/4 ≤ 1).trans hm)
      (by positivity) (Real.exp_pos _).le
  rw [F,div_mul_eq_mul_div,le_div_iff₀ (speed e.root _ _),den]
  have hz : 256*δ ≤ 1 := by linarith only [e.small]
  change 16*δ*(lin p c s + Real.exp r*quad p c s) ≤ num p c s r * quad p c s
  linarith only [mul_pos (Real.exp_pos r) hq,mul_le_mul_of_nonneg_right (e.left hs.2 r) hq.le,
    mul_le_mul_of_nonneg_left hl hδ.le,hh,mul_le_mul_of_nonneg_right hu hq.le,
    mul_le_mul_of_nonneg_right hz (mul_pos (Real.exp_pos r) hq).le]

end Zone

end DH5.Line.Sky
end
