module

public import Solution.ShotClose

/-! ### One or two intersections from the signs at separated launches -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {J : Cuts} {q : Param} {ε β z r s : ℝ}

theorem intermediate (h : ∀ t ∈ Icc r s, L.Good J q t) (hrs : r < s)
    (hi : L.gap J q r * L.gap J q s < 0) : ∃ t ∈ Ioo r s, L.gap J q t = 0 := by
  have hc : ContinuousOn (L.gap J q) (Icc r s) := fun t ht =>
    ((h _ ht).cont.comp (x := t) (f := fun x => (q,x))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hh : ∃ t ∈ Icc r s, L.gap J q t = 0 := by
    rcases mul_neg_iff.mp hi with ⟨hp,hn⟩|⟨hn,hp⟩
    · exact intermediate_value_Icc' hrs.le hc ⟨hn.le,hp.le⟩
    exact intermediate_value_Icc hrs.le hc ⟨hn.le,hp.le⟩
  obtain ⟨t,ht,he⟩ := hh
  exact ⟨t,⟨ht.1.lt_of_ne (by rintro rfl; simp [he] at hi),
    ht.2.lt_of_ne (by rintro rfl; simp [he] at hi)⟩,he⟩

theorem once (hm : Models q ε β) (h : ∀ t ∈ Icc r s, L.Good J q t) (hrs : r < s)
    (hr : 0 < L.gap J q r) (hs : L.gap J q s < 0) :
    ∃ C, marked (L.X ε β q.1) m₀ C := by
  obtain ⟨t,ht,he⟩ := intermediate h hrs (mul_neg_of_pos_of_neg hr hs)
  obtain ⟨C,hc,_⟩ := (h t (Ioo_subset_Icc_self ht)).close hm he
  exact ⟨_,hc⟩

theorem twice (hm : Models q ε β) (h : ∀ t ∈ Icc r s, L.Good J q t) (hz : z ∈ Ioo r s)
    (hr : L.gap J q r < 0) (hu : 0 < L.gap J q z) (hs : L.gap J q s < 0) :
    Two (L.X ε β q.1) := by
  obtain ⟨x,hx,he⟩ := intermediate (fun t ht => h t (Icc_subset_Icc_right hz.2.le ht))
    hz.1 (mul_neg_of_neg_of_pos hr hu)
  obtain ⟨y,hy,hf⟩ := intermediate (fun t ht => h t (Icc_subset_Icc_left hz.1.le ht))
    hz.2 (mul_neg_of_pos_of_neg hu hs)
  exact two hm (h x ⟨hx.1.le,hx.2.le.trans hz.2.le⟩) (h y ⟨hz.1.le.trans hy.1.le,hy.2.le⟩)
    he hf (hx.2.trans hy.1).ne

end DH5.Three.Law
end
