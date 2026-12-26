module

public import Solution.Effects

/-! ### Physical trajectories in the signed slope chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Chart

open Scalar

variable {p : Params} {s u : ℝ → ℝ} {t τ : ℝ}

theorem derive_point (hu : u t ≠ 0) (hs : HasDerivAt s (τ * den p (s t) (u t) / u t) t)
    (hd : HasDerivAt u (-τ * num p (s t) (u t)) t) :
    HasDerivAt (fun r => point (s r) (u r)) (τ • (normalField p).eval (point (s t) (u t))) t := by
  rw [eval p _ hu]
  convert (hd.inv hu).smul ((hasDerivAt_const _ (1:ℝ)).prodMk hs) using 1
  · rfl
  ext <;> dsimp <;> field_simp <;> ring

def domain (p : Params) := {z : Point | 0 < den p z.1 z.2 * z.2}
def rate (p : Params) (s u : ℝ) := u / den p s u

theorem frame (p : Params) : Frame (normalField p) (F p) (rate p) point (domain p) := by
  constructor
  · exact isOpen_lt continuous_const (by unfold den M G; fun_prop)
  · apply ContinuousOn.div continuousOn_snd
    · unfold den M G; fun_prop
    exact fun _ h => left_ne_zero_of_mul (ne_of_gt h)
  intro z t ht hd
  have hp : 0 < den p t (z t) * z t := ht
  have hg := left_ne_zero_of_mul hp.ne'
  have hz := right_ne_zero_of_mul hp.ne'
  apply derive_point (s := fun s => s) hz
  · rw [rate,div_mul_cancel₀ _ hg,div_self hz]
    exact hasDerivAt_id' t
  unfold rate
  convert hd using 1
  rw [F]; ring

theorem regular (p : Params) : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (F p)) (domain p) := by
  apply ContDiffOn.div _ _ (fun _ h => left_ne_zero_of_mul (ne_of_gt h)) <;>
    simp only [num,den,m₁,M,G,P] <;> fun_prop

theorem rate_pos {a b : ℝ} (h : 0 < den p a b * b) : 0 < rate p a b := by
  rw [rate,div_pos_iff]
  rw [mul_pos_iff] at h
  tauto

end DH5.Chart
end
