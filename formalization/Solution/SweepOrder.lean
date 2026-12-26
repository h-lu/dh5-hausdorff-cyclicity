module

public import Solution.SweepDomain

/-! ### Strict quasiconvexity of angle as a function of radius -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Sweep

variable {A : Sweep} {x y z α β γ : ℝ} {C D : Orbit}

theorem Mark.signs (h : A.Mark x α C) :
    ∀ᶠ a in 𝓝 x, a ∈ A.dom →
      Sides (floquetMultiplier (A.Y α) C) x α a (A.g a) := by
  obtain ⟨f,h₀,hf,he⟩ := oriented.graph A.sign A.zero h.cycle h.bent
  rw [h.at_x] at h₀ hf he
  have ht : Tendsto f (𝓝 x) (𝓝 α) := h₀ ▸ hf.tendsto
  have hb : α < A.L + Real.pi := by linarith only [A.width,h.upper]
  filter_upwards [ht.eventually_const_lt h.lower,ht.eventually_lt_const hb,he]
    with a ha hl he' hu
  obtain ⟨hs,D,hd,hx⟩ := he'
  have hk := mark hu
  have hj : |f a-A.g a| < Real.pi := by
    rw [abs_lt]; constructor <;> linarith only [A.width,ha,hl,hk.lower,hk.upper]
  have hh := oriented.unique A.sign A.zero hj hk.cycle hd
  exact (hh.resolve_right (fun hd' => hk.cycle.1.span_ne hd.1 hd'
    (hk.at_x.trans hx.symm))).1.symm ▸ hs

theorem no_max (hx : x ∈ A.dom) (hz : z ∈ A.dom)
    (hy : y ∈ Ioo x z) (hh : IsMaxOn A.g (Icc x z) y) : False := by
  have hu := A.connected.out hx hz
  have k := mark (hu (Ioo_subset_Icc_self hy))
  have he := k.signs.and (eventually_mem_set.mpr (Icc_mem_nhds hy.1 hy.2))
  rcases le_total (floquetMultiplier (A.Y (A.g y)) (A.cy y)) 1 with ht|ht
  · obtain ⟨u,⟨hf,hu'⟩,hy'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ u in 𝓝[<] y, u < y from self_mem_nhdsWithin)).exists
    exact ((hf (hu hu')).leftUp hy' ht).not_ge (hh hu')
  obtain ⟨u,⟨hf,hu'⟩,hy'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ u in 𝓝[>] y, y < u from self_mem_nhdsWithin)).exists
  exact ((hf (hu hu')).rightUp hy' ht).not_ge (hh hu')

theorem convex_angle (hx : x ∈ A.dom) (hz : z ∈ A.dom) (hxy : x < y) (hyz : y < z) :
    A.g y < A.g x ∨ A.g y < A.g z := by
  obtain ⟨s,hs,hh⟩ := isCompact_Icc.exists_isMaxOn ⟨y,hxy.le,hyz.le⟩ (segment hx hz)
  have hgt : A.g y < A.g s := (hh (show y ∈ Icc x z from ⟨hxy.le,hyz.le⟩)).lt_of_ne
    fun he => no_max hx hz ⟨hxy,hyz⟩ fun t ht => (hh ht).trans_eq he.symm
  rcases hs.1.eq_or_lt with rfl|h₁
  · exact Or.inl hgt
  rcases hs.2.eq_or_lt with rfl|h₂
  · exact Or.inr hgt
  exact (no_max hx hz ⟨h₁,h₂⟩ hh).elim

theorem Mark.stable (h : A.Mark x α C) (k : A.Mark y β D)
    (hxy : x < y) (ha : β ≤ α) : floquetMultiplier (A.Y α) C < 1 := by
  obtain ⟨s,⟨_,hh⟩,hs⟩ := (h.right.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hxy))).exists
  have hu := convex_angle h.mem k.mem hs.1 hs.2
  rw [h.value,k.value] at hu
  exact lt_of_not_ge fun hl => (hh.rightUp hs.1 hl).not_ge
    (hu.elim (fun t => t.le) (fun t => t.le.trans ha))

theorem Mark.unstable (h : A.Mark x α C) (k : A.Mark y β D)
    (hxy : x < y) (ha : α ≤ β) : 1 < floquetMultiplier (A.Y β) D := by
  obtain ⟨s,hh,hs⟩ := ((k.signs.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hxy))).exists
  have hu := convex_angle h.mem k.mem hs.1 hs.2
  rw [h.value,k.value] at hu
  exact lt_of_not_ge fun hl => ((hh (A.connected.out h.mem k.mem
    (Ioo_subset_Icc_self hs))).leftUp hs.2 hl).not_ge
    (hu.elim (fun t => t.le.trans ha) (fun t => t.le))

end DH5.Sweep
end
