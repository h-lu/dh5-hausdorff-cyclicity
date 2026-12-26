module

public import Solution.RoofScale

/-! ### Existence from a uniform speed bound on a rectangle -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.System

open Scalar
variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {F : System Λ} {p : Λ} {a b m z : ℝ}

theorem bounded (hab : a ≤ b) (hm : 0 < m)
    (h : ∀ t ∈ Icc a b, ∀ y, |y-z| ≤ (b-a)*m →
      (p,t,y) ∈ F.domain ∧ |F.rhs p t y| < m) :
    ∃ u, F.Path b (p,a,z) u ∧ ∀ t ∈ Icc a b, |u t-z| ≤ (b-a)*m := by
  let K : Set Point := {w | w.1 ∈ Icc a b ∧ |w.2-z| ≤ (w.1-a)*m}
  have hK (w : Point) (hw : w ∈ K) : |w.2-z| ≤ (b-a)*m :=
    hw.2.trans (mul_le_mul_of_nonneg_right (sub_le_sub hw.1.2 le_rfl) hm.le)
  have hk : IsCompact K := by
    have hc : IsClosed K := (isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (show Continuous (fun w : Point => |w.2-z|) by fun_prop)
        (show Continuous (fun w : Point => (w.1-a)*m) by fun_prop))
    apply (isCompact_Icc.prod (isCompact_Icc (a := z-(b-a)*m) (b := z+(b-a)*m))).of_isClosed_subset hc
    intro w hw
    exact ⟨hw.1,by constructor <;> linarith only [(abs_le.mp (hK w hw)).1,(abs_le.mp (hK w hw)).2]⟩
  have hs (t) (ht : t ∈ Ico a b) (u : ℝ → ℝ) (hu : (t,u t) ∈ K)
      (hd : HasDerivAt u (F.rhs p t (u t)) t) :
      ∀ᶠ s in 𝓝[>] t, (s,u s) ∈ K := by
    have hv := abs_lt.mp (h _ hu.1 _ (hK _ hu)).2
    have hg := ((hasDerivAt_id' t).sub_const a).mul_const m
    have hi := after_pos (hg.sub (hd.sub_const z)) (by simpa using sub_pos.mpr hv.2)
    have hj := after_pos (hg.add (hd.sub_const z)) (by dsimp at hv; linarith only [hv.1])
    have hh : |u t-z| ≤ (t-a)*m := hu.2
    filter_upwards [hi,hj,Ioo_mem_nhdsGT ht.2] with s h₁ h₂ h₃
    exact ⟨⟨ht.1.trans h₃.1.le,h₃.2.le⟩,abs_le.mpr (by
      simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂
      dsimp only
      constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,h₁,h₂])⟩
  obtain ⟨u,hu,hh⟩ := confined hab hk (F := F.rhs p)
    (fun w hw => F.nice p (h _ hw.1 _ (hK w hw)).1) (x := z)
    ⟨left_mem_Icc.mpr hab,by simp⟩ hs
  exact ⟨u,(path_iff hab).mpr ⟨hu,fun _ ht => ⟨(h _ ht _ (hK _ (hh _ ht).1)).1,
    (hh _ ht).2⟩⟩,fun _ ht => hK _ (hh _ ht).1⟩

end DH5.Three.System
end
