module

public import Solution.ProfileOrbit

/-! ### Uniform size control and the oriented angular inequality -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X Y : QuadField} {m p v : Point} {σ α β : ℝ} {C D : Orbit}

open Profile
def SmallRadius (R : Point → ℝ) := size R ≤ 2 ∧ 1/2 ≤ R down

theorem small_radii : ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → ∀ C, marked X m C →
    SmallRadius (rad C m) := by
  let l := choices (𝓝 base) localZero
  let k := choices l (fun z => marked z.1 z.2)
  have hx : Tendsto Prod.fst l (𝓝 base) := choices_fst
  have hm : ∀ᶠ z in l, localZero z.1 z.2 := choices_prop
  have hv : Tendsto Prod.fst k l := choices_fst
  have hh : ∀ᶠ q in k, marked q.1.1 q.1.2 q.2 := choices_prop
  have ht := Gauge.tends (D := Prod.snd) (hx.comp hv) ((mark_limit hx hm).1.comp hv)
    ((hh.and (hv.eventually hm)).mono fun _ h => ⟨h.1,h.2.1⟩)
  refine (choices_iff (P := localZero) (Q := fun q => ∀ C, marked q.1 q.2 C →
    SmallRadius (rad C q.2))).mp (choices_iff (P := fun z : QuadField × Point => marked z.1 z.2)
      (Q := fun q => SmallRadius (rad q.2 q.1.2)) |>.mp ?_)
  filter_upwards [hh,ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with q h he
  change Gauge.spread q.2 q.1.2 < 1/2 at he
  unfold Gauge.spread at he
  unfold SmallRadius size down
  constructor <;> linarith only [he,le_abs_self (rad q.2 q.1.2 (0,-1)-1),
    neg_le_abs (rad q.2 q.1.2 (0,-1)-1),rad_nonneg h.2 (1,0),rad_nonneg h.2 (-1,0),
    rad_nonneg h.2 (0,1)]

theorem oriented.full (h : oriented X m σ C) (hz : X.eval m = 0) :
    Full X m σ (rad C m) := by
  intro v hv
  obtain ⟨hr,hp⟩ := rad_hit h.1.2 hv
  have he := h.2 _ hp
  unfold turns at he
  rw [add_sub_cancel_left,← one_smul ℝ (X.eval _),det_scale,mul_one,mul_left_comm] at he
  refine ⟨hr,?_⟩
  rw [ang,vel,lifted_eq hz hr]
  have hl (u : Point) (a : ℝ) : det2 v (a • u) = a*det2 v u := by
    simpa only [one_smul,one_mul] using det_scale 1 a v u
  rw [hl,mul_left_comm]
  exact mul_pos (by positivity) (pos_of_mul_pos_right he (inv_pos.mpr hr).le)

theorem SmallRadius.abs_bound {R : Point → ℝ} (hh : SmallRadius R)
    (h : Profile X m R) (v : Point) : |R v| ≤ 4*dist v 0 := by
  have hg := h.diff v 0
  rw [h.origin,sub_zero] at hg
  rw [abs_of_nonneg (h.nn _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (by linarith only [hh.1]) dist_nonneg)

end DH5
end
