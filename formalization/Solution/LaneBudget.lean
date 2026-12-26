module

public import Solution.LaneGrad

/-! ### Controlling accumulated errors by time and signed displacement -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def Budget (q : Data) (T : ℝ) (r w U : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, ∃ d, HasDerivAt U d t ∧ err q (r t) (w t) ≤ d

def toll (q : Data) (r w : ℝ → ℝ) (t : ℝ) :=
  3*|q.p| *t - 2*(r t+20*w t)

variable {q : Data} {u T t : ℝ} {r w j a b n f : ℝ → ℝ}
variable {U : ℝ → ℝ} (e : Flight q u T r w)
include e

theorem Flight.budget : Budget q T r w (fun t => 6*tiny*t) := by
  intro t ht
  exact ⟨6*tiny,by simpa using (hasDerivAt_id' t).const_mul (6*tiny),(e.strip _ ht).err_small⟩

theorem Flight.signed_budget (hd : 0 ≤ q.d) (hj : 0 ≤ q.j)
    (hh : 100*|q.h|/u^3 ≤ q.j/u^2) : Budget q T r w (toll q r w) := by
  intro t ht
  have hf := e.strip t ht
  have hp := e.basic.pos
  have hv := vp (r t)
  have h₀ : 100*|H q (r t)| ≤ q.j*v (r t)^2 := by
    rw [H,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (v (r t))),abs_of_pos (by positivity : 0<1+v (r t))]
    have h₁ : u*(1+v (r t)) ≤ 1 := by
      have h₂ := hf.near
      unfold tiny at h₂
      linarith only [h₂,e.basic.small]
    have h₃ : 100*|q.h| ≤ q.j*u := by field_simp at hh; rwa [mul_comm q.j]
    have h₄ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ v (r t)^2*(1+v (r t)))
    linarith only [h₄,mul_le_mul_of_nonneg_left h₁ (mul_nonneg hj (sq_nonneg (v (r t))))]
  refine ⟨_,((hasDerivAt_id' t).const_mul (3*|q.p|)).sub
    (((e.dr ht).add ((e.dw ht).const_mul 20)).const_mul 2),?_⟩
  linarith only [hf.inward hd hj h₀]

theorem Flight.toll_cost {K : ℝ} (hk : 1 ≤ K) (he : Real.exp (r T) = K*u) :
    toll q r w T-toll q r w 0 ≤ 3*|q.p| *T+2*length u r+1 := by
  have hu := e.basic.pos
  have hh : Real.log u ≤ r T := by
    rw [Real.log_le_iff_le_exp hu,he]; exact le_mul_of_one_le_left hu.le hk
  have hw := (e.strip _ (left_mem_Icc.mpr e.duration.le)).slim
  unfold tiny at hw
  unfold toll length
  linarith only [hw,hh,(e.strip _ (right_mem_Icc.mpr e.duration.le)).pos]

theorem Budget.inc (h : Budget q T r w U) (hi : t ∈ Icc 0 T) : U t ≤ U T := by
  apply Core.inc hi.2
  intro s hs
  have hs' : s ∈ Icc 0 T := ⟨hi.1.trans hs.1,hs.2⟩
  obtain ⟨d,hd,he⟩ := h s hs'
  have := (e.strip _ hs').pos
  exact ⟨_,hd,le_trans (by unfold err; positivity) he⟩

end DH5.Line.Lane
end
