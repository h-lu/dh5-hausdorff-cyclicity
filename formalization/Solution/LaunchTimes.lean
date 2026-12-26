module

public import Solution.ShotAngles

/-! ### Three log abscissas and the uniform small scales of the construction -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k B ε c d z : ℝ} (S : Setup k)

def start (ε : ℝ) := -(S.A+1)/ε^3
def middle (ε : ℝ) := -S.A/ε^3
def finish (B ε : ℝ) := -B/ε^2

def initialDepth (ε : ℝ) := (S.A+1)/ε
theorem start_eq (ε : ℝ) : S.start ε = -(S.initialDepth ε)/ε^2 := by
  unfold start initialDepth
  ring

theorem start_lt (he : 0 < ε) : S.start ε < S.middle ε := by
  unfold start middle
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

theorem start_depth : Tendsto S.initialDepth (𝓝[>] 0) atTop := by
  have hp := S.margin.depth
  simpa only [initialDepth,div_eq_mul_inv] using!
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (show 0 < S.A+1 by positivity)

theorem ordered (B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), S.middle ε ∈ Ioo (S.start ε) (finish B ε) := by
  have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := hh.const_mul B
  rw [mul_zero] at ht
  filter_upwards [eventually_mem_nhdsWithin,ht.eventually_lt_const S.margin.depth] with e he h₁
  change 0 < e at he
  refine ⟨S.start_lt he,?_⟩
  rw [middle,finish,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right h₁ (sq_pos_of_pos he)]

def launch (q : Param) (j z : ℝ) := if j = 1 then z else S.L.across q z

@[simp] theorem launch_right (q : Param) (z : ℝ) : S.launch q 1 z = z := by simp [launch]
@[simp] theorem launch_left (q : Param) (z : ℝ) : S.launch q (-1) z = S.L.across q z := by
  norm_num [launch]

variable {S} {j : ℝ}
namespace Window
variable (h : S.Window B ε c d)
include h

theorem shift (hj : sense j) (hz : z ≤ finish B ε) :
    |S.launch (c,ε^2,d) j z-z| ≤ 4*S.U/ε^2 := by
  rcases hj with rfl|rfl
  · have hp := S.U_pos
    rw [launch_right,sub_self,abs_zero]; positivity
  rw [launch_left]
  exact (h.roof_info hz).2.1

theorem early (hj : sense j) (hz : z ≤ finish B ε) :
    S.launch (c,ε^2,d) j z ≤ -1/ε^2 := by
  have he := h.pos
  have hh := (abs_le.mp (h.shift hj hz)).2
  unfold finish at hz
  rw [le_div_iff₀ (sq_pos_of_pos he)] at hz hh ⊢
  linarith only [hz,hh,h.deep]

theorem landed (hj : sense j) (hz : z ≤ finish B ε) :
    S.L.land S.J (c,ε^2,d) j (S.launch (c,ε^2,d) j z) ∈ sectionSet S.J S.r j := by
  rcases hj with rfl|rfl
  · simpa using h.right_end hz
  simpa using h.left_end hz

theorem start_path (hj : sense j) (hz : z ≤ finish B ε) :
    ∃ u, S.L.RampPath j (c,ε^2,d) (S.launch (c,ε^2,d) j z) S.J.Z u :=
  (S.ramp _ hj).path (h.ramp _ hj) ((h.toActive.depth (B := 1) le_rfl
    (h.early hj hz)).trans h.step.le)

end Window

end DH5.Three.Setup
end
