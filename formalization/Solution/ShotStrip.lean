module

public import Solution.RampEnvelope

/-! ### Continuation when all partial solutions stay strictly within the section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.System

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {F : System Λ} {p : Λ} {a b x c r : ℝ}

theorem strip (hab : a ≤ b) (hx : |x-c| < r)
    (h : ∀ t ∈ Icc a b, ∀ y, |y-c| ≤ r → (p,t,y) ∈ F.domain)
    (bound : ∀ s ∈ Icc a b, ∀ u, F.Path s (p,a,x) u →
      (∀ t ∈ Icc a s, |u t-c| ≤ r) → |u s-c| < r) :
    ∃ u, F.Path b (p,a,x) u ∧ ∀ t ∈ Icc a b, |u t-c| ≤ r := by
  let K := Icc a b ×ˢ Icc (c-r) (c+r)
  have ht (w : Point) (hw : w ∈ K) : |w.2-c| ≤ r :=
    abs_le.mpr (by constructor <;> linarith only [hw.2.1,hw.2.2])
  obtain ⟨u,hu,hc,hd⟩ := Scalar.on_compact hab x (isCompact_Icc.prod isCompact_Icc) (K := K)
    (F := F.rhs p) (fun w hw => F.nice p (h _ hw.1 _ (ht _ hw)))
  have hp (t) (ht : t ∈ Icc a b) (hr : |u t-c| ≤ r) :
      (p,t,u t) ∈ F.domain ∧ HasDerivAt u (F.rhs p t (u t)) t :=
    ⟨h _ ht _ hr,hd t ht ⟨ht,by constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2]⟩⟩
  have he (t) (ht : t ∈ Icc a b) : |u t-c| ≤ r := by
    by_contra! hn
    have hi : ContinuousOn (fun s => |u s-c|) (Icc a t) :=
      ((hc.sub continuousOn_const).abs).mono (Icc_subset_Icc_right ht.2)
    obtain ⟨s,hs,hh⟩ := intermediate_value_Icc ht.1 hi ⟨by simpa [hu] using hx.le,hn.le⟩
    let S := (fun s => |u s-c|) ⁻¹' {r} ∩ Icc a t
    have hk : IsCompact S := isCompact_Icc.of_isClosed_subset
      (by rw [show S = Icc a t ∩ (fun s => |u s-c|) ⁻¹' {r} by exact inter_comm _ _]
          exact hi.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_right
    obtain ⟨z,⟨hz,hz'⟩,hm⟩ := hk.exists_isLeast ⟨s,hh,hs⟩
    change |u z-c| = r at hz
    have hu' (y) (hy : y ∈ Icc a z) : |u y-c| ≤ r := by
      by_contra! hj
      have hc' := hi.mono (Icc_subset_Icc_right (show y ≤ t from hy.2.trans hz'.2))
      obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hy.1 hc' ⟨by simpa [hu] using hx.le,hj.le⟩
      have hh' : z ≤ w := hm ⟨hw',hw.1,hw.2.trans (hy.2.trans hz'.2)⟩
      have he := hw.2.antisymm (hy.2.trans hh')
      exact hj.ne (by simpa only [he] using hw'.symm)
    have hb : z ∈ Icc a b := ⟨hz'.1,hz'.2.trans ht.2⟩
    exact hz.not_lt (bound z hb u ((path_iff hb.1).mpr ⟨hu,fun _ hy =>
      hp _ ⟨hy.1,hy.2.trans hb.2⟩ (hu' _ hy)⟩) hu')
  exact ⟨u,(path_iff hab).mpr ⟨hu,fun _ ht => hp _ ht (he _ ht)⟩,he⟩

end DH5.Three.System
end
