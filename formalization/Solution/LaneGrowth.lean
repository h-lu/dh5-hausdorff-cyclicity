module

public import Solution.LaneTrack

/-! ### Growth estimates in terms of the initial inverse abscissa -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def θ (r : ℝ) := min 1 (v r)
theorem θp (r : ℝ) : 0 < θ r := lt_min one_pos (vp r)
theorem θl (r : ℝ) : θ r ≤ 1 := min_le_left _ _
theorem DM (r : ℝ) : dm r ≤ θ r := le_min (dm_range r).2.1 (dm_range r).2.2
theorem trange (r : ℝ) : 1-m r ≤ θ r := by
  apply le_min (sub_le_self _ (mp _).le)
  rw [small_m]; exact mul_le_of_le_one_right (vp _).le (ml _)

namespace Narrow
variable {q : Data} {u T t ω : ℝ} {r w : ℝ → ℝ} (e : Narrow q u T r w ω)
include e

theorem growth (ht : t ∈ Icc 0 T) :
    Env t (v (r t)) (v (r 0)) 0.001 := by
  rw [Env,abs_of_pos (vp _),v,v,Ew,← Real.exp_add,Real.exp_le_exp]
  have hh := Core.climb (f := r) (K := -0.001) ht.1 (by
    intro s hs
    have hi : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    exact ⟨_,e.dr hi,neg_le_neg ((le_abs_self _).trans
      ((e.strip _ hi).radial.1.trans (by norm_num [tiny])))⟩)
  linarith only [hh]

theorem angle (ht : t ∈ Icc 0 T) :
    Env t (θ (r t)) (θ (r 0)) 0.001 := by
  rw [Env,abs_of_pos (θp _),θ,θ,min_mul_of_nonneg _ _ (Ew_pos _ _).le]
  apply le_min
  · rw [one_mul]
    exact (min_le_left _ _).trans (Real.one_le_exp (by have := ht.1; positivity))
  exact (min_le_right _ _).trans (e.growth ht).le

theorem drift (ht : t ∈ Icc 0 T) :
    Env t (offset q (r t)) (offset q (r 0)) 0.002 := by
  have hg := e.growth ht
  have h₁ := (hg.cmul (le_refl |q.d|)).rate ht.1 (by norm_num : (0.001:ℝ) ≤ 0.002)
  have h₂ := ((hg.mul hg).cmul (le_refl |q.j|)).rate ht.1
    (by norm_num : (0.001:ℝ)+0.001 ≤ 0.002)
  rw [Env,abs_of_nonneg (by unfold offset; positivity : 0 ≤ offset q (r t)),offset,offset,
    abs_mul q.d (v (r 0)),abs_mul q.j (v (r 0)^2),abs_of_pos (vp _),
    abs_of_nonneg (sq_nonneg (v (r 0))),sq,sq,add_mul]
  exact add_le_add h₁ h₂

theorem drift₁ (ht : t ∈ Icc 0 T) :
    Env t (P₁ q (r t)) (2*offset q (r 0)) 0.002 := by
  apply le_trans _ ((e.drift ht).scale (show (0:ℝ) ≤ 2 by norm_num) :
    |2*offset q (r t)| ≤ _)
  have hh := abs_sub (-(q.d*v (r t))) (2*(q.j*v (r t)^2))
  rw [P₁,mul_assoc,abs_mul (2:ℝ) (offset _ _),abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (by unfold offset; positivity : 0 ≤ offset q (r t))]
  rw [abs_neg,abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  unfold offset
  linarith only [hh,abs_nonneg (q.d*v (r t))]

theorem span_bound (ht : t ∈ Icc 0 T) :
    Env t (span q (r t)) (span q (r 0)) 0.002 :=
  ((e.angle ht).rate ht.1 (by norm_num : (0.001:ℝ) ≤ 0.002)).add (e.drift ht)

theorem dm (ht : t ∈ Icc 0 T) : Env t (Lane.dm (r t)) (θ (r 0)) 0.001 := by
  rw [Env,abs_of_nonneg (dm_range _).1]
  exact (DM _).trans (e.angle ht).le

end Narrow

end DH5.Line.Lane
end
