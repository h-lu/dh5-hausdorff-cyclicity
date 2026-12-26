module

public import Solution.CoreEntry

/-! ### Normalized data and bounds at the incoming section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Core

def incoming := (1000000 : ℝ)

theorem incoming_eq : incoming = 1000000 := rfl

namespace Core
variable {p : Params} {c : ℝ}

theorem norm (e : Scale p c (unit p c)) :
    |(data p c).b| ≤ 1 ∧ |(data p c).a| ≤ 1 ∧ |(data p c).H| ≤ 1 ∧
    max |(data p c).b| (max |(data p c).a| |(data p c).H|) = 1 := by
  dsimp [data]
  have hu := e.pos
  have h₁ := div_le_one_of_le₀ e.linear hu.le
  have h₂ := div_le_one_of_le₀ e.constant (sq_nonneg _)
  have h₃ := div_le_one_of_le₀ e.shift (pow_pos hu 3).le
  rw [abs_div,abs_neg,abs_div,abs_div,abs_of_pos hu,abs_of_pos (pow_pos hu 2),
    abs_of_pos (pow_pos hu 3)]
  refine ⟨h₁,h₂,h₃,le_antisymm (max_le h₁ (max_le h₂ h₃)) ?_⟩
  rcases e.full with h|h|h
  · rw [h,div_self hu.ne']; exact le_max_left _ _
  · rw [h,div_self (pow_pos hu 2).ne']; exact le_max_of_le_right (le_max_left _ _)
  rw [h,div_self (pow_pos hu 3).ne']; exact le_max_of_le_right (le_max_right _ _)

end Core

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {K σ : ℝ}

theorem Lane.Family.bound {l : Filter ℕ} {z : ℕ → Point} {q : ℕ → Lane.Shot}
    (e : Lane.Family l p c Γ σ K z q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, graph (p i) (c i) (Γ i) (σ*K) ≤ δ+2*|(data (p i) (c i)).H|/K := by
  filter_upwards [e.passage,(e.seq.core (σ*K)).filter_mono e.le,
    (e.long.decay one_pos 2).eventually_lt_const hδ] with i hi ht hd
  rw [hi.floor ht]
  apply (hi.flight.finish_height hi.finish hi.pos).trans
  apply add_le_add
  · simpa only [Function.comp_apply,one_mul] using hd.le
  have hs : |σ| = 1 := by rcases sq_eq_one_iff.mp hi.sign with h|h <;> simp [h]
  dsimp [Lane.coeff,data]
  rw [abs_mul,abs_neg,hs,one_mul,abs_div,abs_of_pos (pow_pos hi.scale.pos 3),
    mul_div_assoc]

variable (e : Along p Γ c)
include e

theorem Along.inbound (hk : 1000000 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, graph (p i) (c i) (Γ i) (-K) ≤ δ+2*|(data (p i) (c i)).H|/K := by
  obtain ⟨_,hq⟩ := e.left (le_refl 1000000) hk
  simpa only [neg_one_mul] using hq.bound hδ

theorem Along.initial (hk : 1000000 ≤ K) :
    ∀ᶠ i in atTop, graph (p i) (c i) (Γ i) (-K) ≤ 1 := by
  filter_upwards [e.scales,e.inbound hk (half_pos one_pos)] with i hi hh
  have hv := (Core.norm hi).2.2.1
  have hK : 0 < K := by linarith only [hk]
  apply hh.trans
  rw [← le_sub_iff_add_le',div_le_iff₀ hK]
  linarith only [hv,hk]

theorem Along.Bsmall : Tendsto (fun i => (data (p i) (c i)).B) atTop (𝓝 0) := by
  simpa only [mul_zero] using! e.lim.cross.mul e.shrink

theorem Along.Csmall : Tendsto (fun i => (data (p i) (c i)).C) atTop (𝓝 0) := by
  simpa using! e.lim.pure.mul (e.shrink.pow 2)

end DH5.Line
end
