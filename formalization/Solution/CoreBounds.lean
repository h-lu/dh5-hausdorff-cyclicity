module

public import Solution.CoreStart

/-! ### Uniform bounds for the scaled graph and its slopes on compact intervals -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

namespace Core

def cap (K : ℝ) := 100*K^2

structure Block (s : Data) (K : ℝ) : Prop where
  large : 1000000 ≤ K
  p : |s.p| ≤ 1
  b : |s.b| ≤ 1
  a : |s.a| ≤ 1
  h : |s.H| ≤ 1
  f : 3/4 ≤ s.f
  B : |s.B| *K ≤ 1/8
  C : |s.C| *cap K ≤ 1/8

variable {s : Data} {K t : ℝ}

theorem Block.high (e : Block s K) (ht : t ∈ Icc (-K) K) :
    F s t (cap K) ≤ 5*K := by
  have hk : 1 ≤ K := by linarith only [e.large]
  have hp := zero_lt_one.trans_le hk
  have hc : K ≤ K^2 := by nlinarith only [hk]
  have hh : 1 ≤ cap K := by unfold cap; linarith only [hc,hk]
  have hz := zero_lt_one.trans_le hh
  have h₁ := mul_le_mul e.b (abs_le.mpr ht) (abs_nonneg _) one_pos.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg s.B)
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp e.p).1 (sq_nonneg t)
  rw [← abs_mul] at h₁ h₂
  have h₄ := (abs_le.mp (h₂.trans e.B)).1
  have h₅ := mul_le_mul_of_nonneg_right (neg_le_abs s.C) hz.le
  have hd : 1/2 ≤ s.f+s.B*t+s.C*cap K := by
    linarith only [e.f,h₄,h₅,e.C]
  have hv : cap K/4 ≤ V s t (cap K) := by
    unfold V
    have ht' := sq_le_sq.mpr ((abs_le.mpr ht).trans (le_abs_self K))
    have := mul_le_mul_of_nonneg_left hd hz.le
    unfold cap at *
    linarith only [this,h₃,ht',hc,hk,(abs_le.mp h₁).2,(abs_le.mp e.a).1]
  rw [F,div_le_iff₀ (lt_of_lt_of_le (by positivity) hv),N]
  have he : 4 ≤ K := by linarith only [e.large]
  linarith only [mul_le_mul_of_nonneg_right ht.2 hz.le,(abs_le.mp e.h).2,
    mul_le_mul_of_nonneg_left hv hp.le,hh,mul_le_mul_of_nonneg_right he hz.le]

theorem Block.bound {p : Params} {c : ℝ} {Γ : Orbit} (e : Block (data p c) K)
    (ha : ∀ t ∈ Icc (-K) K, At p c Γ t) (h₀ : graph p c Γ (-K) ≤ 1) (ht : t ∈ Icc (-K) K) :
    graph p c Γ t ≤ cap K := by
  have hk : 1 ≤ K := by linarith only [e.large]
  have hc : 1 ≤ K^2 := one_le_pow₀ hk
  have hd : graph p c Γ (-K) ≤ cap K := by unfold cap; linarith only [hc,h₀]
  by_contra! h
  have hu : ContinuousOn (graph p c Γ) (Icc (-K) t) :=
    fun r hr => (ha r ⟨hr.1,hr.2.trans ht.2⟩).ode.continuousAt.continuousWithinAt
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht.1 hu ⟨hd,h.le⟩
  have hm : r ∈ Icc (-K) K := ⟨hr.1,hr.2.trans ht.2⟩
  have hb := (ha r hm).tangent (ha (-K) (left_mem_Icc.mpr (ht.1.trans ht.2)))
  rw [he] at hb
  have h₁ := mul_le_mul_of_nonneg_right (e.high hm) (sub_nonneg.mpr hr.1)
  have h₂ := mul_le_mul_of_nonneg_left hm.2 (show 0 ≤ K by linarith only [hk])
  unfold cap at *
  linarith only [hc,h₀,hb,h₁,h₂]

theorem slope {p : Params} {c : ℝ} {Γ : Orbit} {R : ℝ}
    (ha : ∀ t ∈ Icc (-(K+1)) (K+1), At p c Γ t ∧ graph p c Γ t ≤ R)
    (ht : t ∈ Icc (-K) K) : |F (data p c) t (graph p c Γ t)| ≤ R := by
  obtain ⟨he,_⟩ := ha t (by constructor <;> linarith only [ht.1,ht.2])
  obtain ⟨hl,hl'⟩ := ha (t-1) (by constructor <;> linarith only [ht.1,ht.2])
  obtain ⟨hr,hr'⟩ := ha (t+1) (by constructor <;> linarith only [ht.1,ht.2])
  rw [abs_le]
  constructor <;> linarith only [he.pos,he.tangent hl,hl',he.tangent hr,hr']

end Core

end DH5.Line
end
