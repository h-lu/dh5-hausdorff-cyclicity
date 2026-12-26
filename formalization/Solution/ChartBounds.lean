module

public import Solution.Curvature

/-! ### Common bounds for supporting functionals and reciprocal radii -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

structure Regular (p : Params) (C : Orbit) : Prop where
  orbit : marked (normalField p) 0 C
  small : slack C ≤ 1
  bound : ∀ z n, Support (normalField p) C 0 z n → |n.1| ≤ 12

variable {p : Params} {C : Orbit} {s u : ℝ} {n z : Point}

theorem between (hc : inside C 0) (hn : Support (normalField p) C 0 z n) (s : ℝ) :
    -V C s ≤ n.1+n.2*s ∧ n.1+n.2*s ≤ U C s := by
  have h := hn.le_rad hc (-1,-s)
  simp only [form,mul_neg,mul_one,← neg_add] at h
  exact ⟨neg_le.mp h,by simpa only [form,mul_one,U] using hn.le_rad hc (1,s)⟩

theorem abs_snd (hc : inside C 0) (hb : slack C ≤ 1)
    (hn : Support (normalField p) C 0 z n) : |n.2| ≤ 2 := by
  have hv := vertical hc hn
  rw [abs_le]
  constructor <;> linarith only [hv.1,hv.2,hb]

theorem regular_of_root (h : marked (normalField p) 0 C)
    (hb : slack C ≤ 1) (he : H p s = 0) (hs : |s| ≤ 2)
    (hm : M p s ≤ 2) (ha : 1/2 ≤ m₁ p s) : Regular p C := by
  have hh {u} (hh : Hit C s u) : |u| ≤ 8 := by
    obtain ⟨n,hn⟩ := support_exists h hh.2
    have hp := congrArg abs (hh.parallel h hn he)
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos (M_pos p s),
      abs_of_pos (show 0 < m₁ p s by linarith only [ha])] at hp
    have h' := mul_le_mul (abs_snd h.2 hb hn) hm (M_pos p s).le (by norm_num)
    linarith only [hp,h',mul_le_mul_of_nonneg_left ha (abs_nonneg u)]
  refine ⟨h,hb,fun z n hn => ?_⟩
  have h₁ := between h.2 hn s
  have h₂ := abs_le.mp (hh (hit_U h.2 s))
  have h₃ := abs_le.mp (hh (hit_V h.2 s))
  have h₄ : |n.2*s| ≤ 2*2 := by
    rw [abs_mul]
    exact mul_le_mul (abs_snd h.2 hb hn) hs (abs_nonneg _) (by norm_num)
  rw [abs_le] at h₄ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.2,h₃.1,h₄.1,h₄.2]

theorem Regular.hit (h : Regular p C) (hs : Hit C s u) :
    |u| ≤ 12+2*|s| := by
  obtain ⟨n,hn⟩ := support_exists h.orbit hs.2
  rw [← hs.support_level hn]
  refine (abs_add_le _ _).trans (add_le_add (h.bound _ _ hn) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_snd h.orbit.2 h.small hn) (abs_nonneg _)

theorem Regular.lip (h : Regular p C) (s t : ℝ) : |U C s - U C t| ≤ 2*|s-t| := by
  have hl (s t : ℝ) : U C s - U C t ≤ 2*|s-t| := by
    obtain ⟨n,hn⟩ := support_exists h.orbit (hit_U h.orbit.2 s).2
    have h₁ := (hit_U h.orbit.2 s).support_level hn
    have h₂ := (between h.orbit.2 hn t).2
    have h₃ : |n.2 * (s-t)| ≤ 2*|s-t| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_snd h.orbit.2 h.small hn) (abs_nonneg _)
    linarith only [h₁,h₂,(abs_le.mp h₃).2]
  have h' := hl t s
  rw [abs_sub_comm] at h'
  exact abs_le.mpr ⟨by linarith only [h'],hl s t⟩

theorem Regular.lower (h : Regular p C) (hs : Hit C s u) :
    (0 < u → -12-rad C 0 (0,-1)*s ≤ u) ∧
    (u < 0 → u ≤ 12-rad C 0 (0,-1)*s) := by
  obtain ⟨hr,hh⟩ := rad_hit h.orbit.2 (v := (0,-1)) (by norm_num)
  obtain ⟨n,hn⟩ := support_exists h.orbit hh
  have he := hn.ray_level hr
  simp only [form,mul_zero,zero_add,mul_neg,mul_one] at he
  have hb := abs_le.mp (h.bound _ _ hn)
  obtain ⟨h₁,h₂⟩ := between h.orbit.2 hn s
  rw [← he]
  rcases hs.cases_of_marked h.orbit with ⟨hu,rfl⟩|⟨hu,rfl⟩
  · exact ⟨fun _ => by linarith only [hb.1,h₂],fun h => (hu.not_gt h).elim⟩
  exact ⟨fun h => (hu.not_gt h).elim,fun _ => by linarith only [hb.2,h₁]⟩

theorem Regular.cubic (h : Regular p C) (s : ℝ) :
    |G p s / M p s| ≤ 12+2*|s| := by
  have h₁ := den_U h.orbit s
  have h₂ := den_V h.orbit s
  unfold den at h₁ h₂
  have hu := (abs_le.mp (h.hit (hit_U h.orbit.2 s))).2
  have hv := (abs_le.mp (h.hit (hit_V h.orbit.2 s))).1
  rw [abs_le,le_div_iff₀ (M_pos p s),div_le_iff₀ (M_pos p s)]
  constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (M_pos p s).le,
    mul_le_mul_of_nonneg_right hv (M_pos p s).le]

end DH5.Chart
end
