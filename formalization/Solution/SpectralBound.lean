module

public import Solution.ReverseOrder

/-! ### The absolute spectral threshold for both time orientations -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem enclosed_push {X Y : QuadField} {m : Point} {l : ℝ} (B : Basis2) (hl : 0 < l)
    (h : ∀ v, X.eval (m+B v) = l • B (Y.eval v)) :
    enclosed X m = enclosed Y 0 := by
  let A := affine m B
  have he : X = Y.pushforward A l := eq_push h
  rw [he,enclosed,enclosed]
  exact cycleMultiplicityIn_pushforward (A := A) hl Y (fun C => by
    simpa only [A,affine_apply,map_zero,add_zero] using inside_affine A C 0)

theorem enclosed_before {p : Params} (h : 0 < p.ε) :
    enclosed (beforeStretch p) m₀ = enclosed (normalField p) 0 :=
  enclosed_push (diagonal p.ε⁻¹ 1 (inv_ne_zero h.ne') one_ne_zero) one_pos
    (fun v => by rw [one_smul]; exact Pre.shift h v)

theorem spectral_source :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ X m l, 0 < l → spectrum X m l ε → enclosed X m ≤ 2 := by
  by_contra hn
  obtain ⟨ε,hε,he⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  have hh (n : ℕ) : ∃ X m l, (0 < l ∧ spectrum X m l (ε n) ∧ ∃ C, marked X m C) ∧
      ¬ enclosed X m ≤ 2 := by
    have h := he n
    push Not at h
    obtain ⟨X,m,l,hl,hx,hm⟩ := h
    refine ⟨X,m,l,⟨hl,hx,?_⟩,hm.not_ge⟩
    by_contra h'
    have ha : firstAlternative X m := Or.inl (not_exists.mp h')
    exact hm.not_ge (ha.enclosed_le.trans (by norm_num))
  choose X m l hh hu using hh
  obtain ⟨p,B,hp,ht,hb⟩ := focus_normalization X m l ε hh (hε.mono_right nhdsWithin_le_nhds)
  obtain ⟨n,⟨_,h₀⟩,h₁⟩ := (hb.and (ht.eventually classification)).exists
  apply hu n
  rw [enclosed_push (B n) (hh n).1 h₀,← enclosed_before (hp.1 n)]
  exact (h₁ m₀ ⟨Pre.zero _,by norm_num [m₀]⟩).enclosed_le

theorem spectral_bound : SpectralBound := by
  obtain ⟨ε₀,h₀,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp spectral_source
  refine ⟨ε₀,h₀,fun X m l ε hs he => ?_⟩
  have hh := h (show ε ∈ Ioo 0 ε₀ from ⟨hs.2.2.1,he⟩)
  rcases hs.2.1.lt_or_gt with ht|ht
  · exact enclosed_reversed (hh _ _ _ (neg_pos.mpr ht) hs.reverse)
  exact hh X m l ht hs

end DH5
end
