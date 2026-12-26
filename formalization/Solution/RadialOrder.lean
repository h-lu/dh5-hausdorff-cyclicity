module

public import Solution.RotatingDisjoint

/-! ### Order of disjoint orbits on every ray -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X Y : QuadField} {m p v : Point} {σ α β : ℝ} {C D : Orbit}

def down : Point := (0,-1)
theorem down_ne : down ≠ 0 := by simp [down]

def span (C : Orbit) (m : Point) := (rad C m down)⁻¹

theorem marked.span_pos (hc : marked X m C) : 0 < span C m :=
  (rad_radius hc down_ne).1

theorem marked.south_point (hc : marked X m C) : m + span C m • down ∈ C :=
  (rad_radius hc down_ne).2.1

theorem marked.cmp (hc : marked X m C) (hd : marked Y m D) (hz : Y.eval m = 0)
    (hj : Disjoint C D) (ht : span C m < span D m) : ∀ p ∈ C, inside D p := by
  obtain ⟨γ,_,_,hγ,_,he,_⟩ := hc.1
  subst C
  obtain ⟨t,ht'⟩ := hc.south_point
  have h₁ : rad D m (γ t-m) < 1 := by
    rw [ht',add_sub_cancel_left,rad_smul hd hc.span_pos,← lt_div_iff₀ (rad_hit hd.2 down_ne).1,one_div]
    exact ht
  have hct : Continuous γ := continuous_iff_continuousAt.mpr fun x => (hγ x).continuousAt
  have hcc : Continuous (fun t => rad D m (γ t-m)) :=
    (hd.profile hz).cont.comp (hct.sub continuous_const)
  rintro _ ⟨s,rfl⟩
  rw [← hd.sublevel]
  by_contra! hh
  obtain ⟨u,hu⟩ := intermediate_value_univ t s hcc (show (1:ℝ) ∈ Icc _ _ from ⟨h₁.le,hh⟩)
  exact Set.disjoint_left.mp hj (mem_range_self u) (hd.level_iff.mp hu)

theorem marked.rad_cmp (hc : marked X m C) (hd : marked Y m D)
    (hi : ∀ p ∈ C, inside D p) (hv : v ≠ 0) : rad D m v < rad C m v := by
  obtain ⟨ht,hp⟩ := rad_hit hc.2 hv
  have hh := hd.sublevel.mpr (hi _ hp)
  rwa [add_sub_cancel_left,rad_smul hd (inv_pos.mpr ht),inv_mul_lt_iff₀ ht,mul_one] at hh

theorem marked.ray_cmp (hc : marked X m C) (hd : marked Y m D)
    (hi : ∀ p ∈ C, inside D p) (hv : v ≠ 0) : (rad C m v)⁻¹ < (rad D m v)⁻¹ :=
  (inv_lt_inv₀ (rad_hit hc.2 hv).1 (rad_hit hd.2 hv).1).mpr (hc.rad_cmp hd hi hv)

theorem marked.span_ne (hc : marked X m C) (hd : marked Y m D) (hj : Disjoint C D) :
    span C m ≠ span D m := fun he =>
  Set.disjoint_left.mp hj hc.south_point (he.symm ▸ hd.south_point)

theorem radial_eq (hc : marked X m C) {s : ℝ} (hs : 0 < s)
    (hh : m+s • down ∈ C) : span C m = s :=
  ((rad_radius hc down_ne).2.2 s hs hh).symm

theorem rotated_zero (hz : X.eval m = 0) (t : ℝ) : (rotate X t).eval m = 0 := by
  rw [rotate_eval,hz,turnVec_zero]

theorem oriented.unique (hs : sense σ) (hz : X.eval m = 0) (ha : |β-α| < Real.pi)
    (hc : oriented (rotate X (σ*α)) m σ C) (hd : oriented (rotate X (σ*β)) m σ D) :
    α = β ∧ C = D ∨ Disjoint C D := by
  rcases lt_trichotomy α β with hl|rfl|hl
  · exact Or.inr (oriented.separate hs hz hl (abs_lt.mp ha).2 hc hd)
  · by_cases he : Disjoint C D
    · exact Or.inr he
    obtain ⟨p,hp,hq⟩ := Set.not_disjoint_iff.mp he
    exact Or.inl ⟨rfl,same_periodic hc.1.1 hd.1.1 hp hq⟩
  exact Or.inr (oriented.separate hs hz hl (by linarith [(abs_lt.mp ha).1]) hd hc).symm

end DH5
end
