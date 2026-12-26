module

public import Solution.LaunchTimes

/-! ### Separation at the entry to the later saddle trajectories -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Setup

open Law
variable {k B ε c j y : ℝ} (S : Setup k)

def memory (j ε : ℝ) :=
  4*S.L.h*Real.exp (-(S.L.rate j/2)*(1/ε-8*S.U)) + 4*S.M j*Real.exp (-1/ε)

theorem forgets (hj : sense j) : Tendsto (S.memory j) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hg := S.γ j hj
  have hi := (small_exp hh eventually_mem_nhdsWithin (half_pos hg)).mul_const
    (Real.exp (S.L.rate j/2*(8*S.U)))
  have ht := (hi.const_mul (4*S.L.h)).add
    ((small_exp hh eventually_mem_nhdsWithin one_pos).const_mul (4*S.M j))
  simp only [zero_mul,mul_zero,add_zero] at ht
  apply ht.congr
  intro e
  unfold memory
  rw [← Real.exp_add,show -(S.L.rate j/2)/e+S.L.rate j/2*(8*S.U) =
    -(S.L.rate j/2)*(1/e-8*S.U) by ring]

structure Spaced (B ε : ℝ) : Prop where
  order : S.middle ε ∈ Ioo (S.start ε) (finish B ε)
  far : 8*S.U < 1/ε
  memory : ∀ j, sense j → S.memory j ε ≤ S.L.h/4

theorem spaced (B : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), S.Spaced B ε := by
  have hi : Tendsto (fun ε : ℝ => 1/ε) (𝓝[>] 0) atTop := by
    simpa using! (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hh : 0 < S.L.h/4 := by linarith only [S.positive]
  filter_upwards [S.ordered B,hi.eventually (eventually_gt_atTop (8*S.U)),
    (S.forgets (.inl rfl : sense 1)).eventually_lt_const hh,
    (S.forgets (.inr rfl : sense (-1))).eventually_lt_const hh] with ε ho hf hr hl
  refine ⟨ho,hf,fun j hj => ?_⟩
  rcases hj with rfl|rfl
  · exact hr.le
  exact hl.le

variable {S}
namespace Window
variable (h : S.Window B ε c 0) (p : S.Spaced B ε)
include h p

theorem stretch (hj : sense j) (hy : y ∈ Icc (S.middle ε) (finish B ε)) :
    1/ε-8*S.U ≤ ε^2*(S.launch (c,ε^2,0) j y-S.launch (c,ε^2,0) j (S.start ε)) := by
  have he := h.pos
  have ht := (abs_le.mp (h.shift hj hy.2)).1
  have hu := (abs_le.mp (h.shift hj (p.order.1.trans p.order.2).le)).2
  rw [← neg_div,div_le_iff₀ (sq_pos_of_pos he)] at ht
  rw [le_div_iff₀ (sq_pos_of_pos he)] at hu
  have hv : ε^2*(S.middle ε-S.start ε) = 1/ε := by unfold start middle; field_simp; ring
  linarith only [ht,hu,hv,mul_le_mul_of_nonneg_left hy.1 (sq_nonneg ε)]

theorem first_close (hj : sense j) (hy : y ∈ Icc (S.middle ε) (finish B ε))
    {u : ℝ → ℝ} (hu : S.L.RampPath j (c,ε^2,0) (S.launch (c,ε^2,0) j (S.start ε)) S.J.Z u) :
    let t := S.launch (c,ε^2,0) j y
    S.launch (c,ε^2,0) j (S.start ε) ≤ t ∧ |u t-root j c| ≤ S.L.h/4 := by
  let t := S.launch (c,ε^2,0) j y
  let z := S.launch (c,ε^2,0) j (S.start ε)
  have hs : 1/ε-8*S.U ≤ ε^2*(t-z) := h.stretch p hj hy
  have hl : z ≤ t := (sub_pos.mp (pos_of_mul_pos_right
    ((sub_pos.mpr p.far).trans_le hs) (sq_nonneg _))).le
  have he : t ≤ -1/ε := h.toActive.depth (B := 1) le_rfl (h.early hj hy.2)
  have ht := he.trans h.step.le
  have hh := (S.ramp j hj).track (h.ramp j hj) ht (hu.part ⟨hl,ht⟩)
  simp only [tiltSize,abs_zero,mul_zero,zero_div,add_zero] at hh
  refine ⟨hl,hh.trans (le_trans ?_ (p.memory j hj))⟩
  unfold memory
  have hp := S.positive
  have hm := S.M_pos j hj
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [decay,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hs (S.γ j hj).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

end Window

end DH5.Three.Setup
end
