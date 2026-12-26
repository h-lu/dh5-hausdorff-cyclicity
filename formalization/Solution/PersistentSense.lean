module

public import Solution.PersistentMark

/-! ### Recovering the angular orientation from a single point -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X Y : QuadField} {m p v : Point} {σ α β : ℝ} {C D : Orbit}

def twist (X : QuadField) (m : Point) := (asField X).Y.dx m

theorem twist_pos {v w u : ℝ} (ha : 0 < v*u) (hb : 0 < w*u) : 0 < v*w := by
  have he := mul_pos ha hb
  rw [show v*u*(w*u) = v*w*u^2 by ring] at he
  exact pos_of_mul_pos_left he (sq_nonneg _)

theorem oriented.twist_pos (ho : oriented X m σ C) (hz : X.eval m = 0) :
    0 < σ * twist X m := by
  have h := ho.1.south_point
  exact DH5.twist_pos (ho.2 _ h) (marked_rotation ho.1 hz (Or.inl h)
    (fun he => ho.1.2.1 (he ▸ h)))

theorem orient_of_twist (hc : marked X m C) (hz : X.eval m = 0)
    (ht : 0 < σ * twist X m) : oriented X m σ C := by
  refine ⟨hc,fun p hp => ?_⟩
  have hh := marked_rotation hc hz (Or.inl hp) (fun he => hc.2.1 (he ▸ hp))
  exact twist_pos ht (by rw [mul_comm]; exact hh)

def orientation (X : QuadField) (m : Point) : ℝ := if 0 ≤ twist X m then 1 else -1

theorem orientation_common (hz : X.eval m = 0) : commonSense X m (orientation X m) := by
  constructor
  · unfold orientation; split <;> simp [sense]
  intro C hc
  apply orient_of_twist hc hz
  have h := hc.south_point
  have hh : twist X m ≠ 0 := left_ne_zero_of_mul (marked_rotation hc hz (Or.inl h)
    (fun he => hc.2.1 (he ▸ h))).ne'
  unfold orientation
  split <;> simp <;> grind

theorem sense_eq (hs : sense σ) (ha : sense α) {v : ℝ} (hx : 0 < σ*v) (hy : 0 < α*v) :
    σ = α := by
  rcases hs with rfl|rfl <;> rcases ha with rfl|rfl <;> norm_num at * <;> linarith

theorem oriented.nearby (ho : oriented X m σ C) (hp : p ∈ C) :
    ∀ᶠ z : QuadField × Point in 𝓝 (X,p), z.1.eval m = 0 → ∀ D, IsPeriodicOrbit z.1 D →
      z.2 ∈ D → oriented z.1 m σ D := by
  have hh : Continuous (fun z : QuadField × Point => σ*det2 (z.2-m) (z.1.eval z.2)) :=
    continuous_const.mul (det_cont.comp ((continuous_snd.sub continuous_const).prodMk
      contDiff_quadField_eval.continuous))
  filter_upwards [ho.1.nearby hp,(hh.tendsto (X,p)).eventually (lt_mem_nhds (ho.2 _ hp))]
    with z hh ht hz D hd hq
  have hc := hh D hd hq
  exact orient_of_twist hc hz (DH5.twist_pos ht
    (marked_rotation hc hz (Or.inl hq) (fun he => hc.2.1 (he ▸ hq))))

end DH5
end
