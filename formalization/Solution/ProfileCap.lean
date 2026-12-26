module

public import Solution.ProfileLimit

/-! ### Any profile below an actual orbit of the same family is regular -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X Y : QuadField} {m p v : Point} {σ α β : ℝ} {C D : Orbit}

theorem turnVec_size (θ : ℝ) (u : Point) : sizeSq (turnVec θ u) = sizeSq u := by
  dsimp [sizeSq,turnVec]
  linear_combination (u.1^2+u.2^2)*Real.cos_sq_add_sin_sq θ

theorem spin_eq_zero (X : QuadField) (σ β : ℝ) (p : Point) :
    (spin X σ β).eval p = 0 ↔ X.eval p = 0 := by
  refine ⟨fun he => ?_,fun h => rotated_zero h _⟩
  by_contra hn
  have h := sizeSq_pos hn
  rw [← turnVec_size (σ*β),← rotate_eval,show rotate X (σ*β) = spin X σ β from rfl,he] at h
  simp [sizeSq] at h

theorem Profile.Closed.capped {R : Point → ℝ} (hs : sense σ) (hz : X.eval m = 0)
    (h : Profile.Closed (spin X σ β) m σ R)
    (hc : marked (spin X σ α) m C)
    (hb : ∀ v, rad C m v ≤ R v) : Profile.Full (spin X σ β) m σ R := by
  intro v hv
  have hr := (rad_hit hc.2 hv).1.trans_le (hb v)
  have hp : m+(R v)⁻¹ • v ∈ disk C := by
    rw [← hc.closed_level,add_sub_cancel_left,rad_smul hc (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact hb v
  have hn : m+(R v)⁻¹ • v ≠ m := by
    simpa only [ne_eq,add_eq_left,smul_eq_zero,not_or] using And.intro (inv_pos.mpr hr).ne' hv
  have ht := marked_rotation hc (rotated_zero hz _) hp hn
  refine ⟨hr,(h.sign v hv).lt_of_ne fun he => ?_⟩
  have hσ : σ ≠ 0 := by rcases hs with rfl|rfl <;> norm_num
  have hu := h.zero_ang ((mul_eq_zero.mp he.symm).resolve_left hσ)
  have he' := (smul_eq_zero.mp hu).resolve_left hr.ne'
  rw [Profile.vel,lifted_eq ((spin_eq_zero _ σ β _).mpr hz) hr] at he'
  have hw := (smul_eq_zero.mp he').resolve_left (by positivity)
  rw [spin_eq_zero] at hw
  rw [(spin_eq_zero _ σ α _).mpr hw] at ht
  simp [det2] at ht

theorem oriented.compare (hs : sense σ) (hz : X.eval m = 0) (ha : |β-α| < Real.pi)
    (hc : oriented (spin X σ α) m σ C) (hd : oriented (spin X σ β) m σ D)
    (he : span C m ≤ span D m) :
    (α = β ∧ C = D) ∨ ∀ p ∈ C, inside D p := by
  rcases oriented.unique hs hz ha hc hd with h|h
  · exact Or.inl h
  exact Or.inr (hc.1.cmp hd.1 (rotated_zero hz _) h (he.lt_of_ne (hc.1.span_ne hd.1 h)))

theorem oriented.order_rad (hs : sense σ) (hz : X.eval m = 0) (ha : |β-α| < Real.pi)
    (hc : oriented (spin X σ α) m σ C) (hd : oriented (spin X σ β) m σ D)
    (he : span C m ≤ span D m) (v : Point) : rad D m v ≤ rad C m v := by
  rcases oriented.compare hs hz ha hc hd he with ⟨_,rfl⟩|h
  · exact le_rfl
  by_cases hv : v = 0
  · simp [hv]
  exact (hc.1.rad_cmp hd.1 h hv).le

end DH5
end
