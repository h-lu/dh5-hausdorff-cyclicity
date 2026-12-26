module

public import Solution.LaneFlat

/-! ### Selection of the two endpoints in the signed line chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

structure Shot where
  T : ℝ
  r : ℝ → ℝ
  w : ℝ → ℝ
  deriving Inhabited

def Shot.Z (d : Shot) := ρ (d.r d.T)*d.w d.T

structure Passage (p : Params) (c σ K : ℝ) (Γ : Orbit) (z : Point) (d : Shot) : Prop where
  mark : marked (normalField p) 0 Γ
  scale : Scale p c (unit p c)
  sign : σ^2 = 1
  wide : 1000000 ≤ K
  arc : Arc p c σ d.T Γ d.r d.w
  entry : point p c σ (d.r 0) (d.w 0) = z
  start : K*unit p c < σ*x p c z
  finish : Real.exp (d.r d.T) = K*unit p c
  flight : Flight (coeff p c σ) (unit p c) d.T d.r d.w

variable {p : Params} {c σ K : ℝ} {Γ : Orbit} {z : Point} {d : Shot}

theorem arrive (hs : σ^2 = 1) (hk : 1000000 ≤ K)
    (hc : marked (normalField p) 0 Γ) (he : Scale p c (unit p c))
    (hp : |A p c| ≤ tiny) (hz : z ∈ Γ) (hi : K*unit p c < σ*x p c z)
    (hw : scaled p c σ z ≤ 2*tiny) :
    ∃ d, Passage p c σ K Γ z d := by
  have hu := he.pos
  have hK : 0 < K := by linarith only [hk]
  have hh : |h p c| < K*unit p c := by
    have h₁ := pow_le_pow_left₀ hu.le he.small 2
    linarith only [he.shift,mul_le_mul_of_nonneg_right h₁ hu.le,
      mul_le_mul_of_nonneg_right hk hu.le,hu]
  obtain ⟨T,r,w,h₁,h₂,h₃⟩ := arc he.root hs hc hz hh hi
  refine ⟨⟨T,r,w⟩,hc,he,hs,hk,h₁,h₂,hi,h₃,h₁.flight ⟨of_scale he hs,?_,hp,le_rfl⟩ ?_⟩
  · rw [v,Real.exp_neg,h₃,← div_eq_mul_inv,div_le_iff₀ (mul_pos hK hu)]
    unfold tiny
    linarith only [mul_le_mul_of_nonneg_right hk hu.le]
  have hz' := coordinates he.root (r 0) (w 0) σ
  rw [h₂] at hz'
  have hr : logX p c σ z = r 0 := by
    rw [logX,hz'.1,← mul_assoc,← sq,hs,one_mul,Real.log_exp]
  rwa [scaled,hr,hz'.2,mul_div_cancel_left₀ _ (ρp _).ne'] at hw

namespace Passage
variable (e : Passage p c σ K Γ z d)
include e

theorem pos : 0 < K := by linarith only [e.wide]

theorem ξ : Real.exp (d.r 0) = σ*x p c z := by
  have hh := (coordinates e.scale.root (d.r 0) (d.w 0) σ).1
  rw [e.entry] at hh
  rw [hh,← mul_assoc,← sq,e.sign,one_mul]

theorem η : ρ (d.r 0)*d.w 0 = y p c z := by
  have hh := (coordinates e.scale.root (d.r 0) (d.w 0) σ).2
  rwa [e.entry,eq_comm] at hh

theorem start_eq : d.r 0 = logX p c σ z := by rw [logX,← e.ξ,Real.log_exp]

theorem end_eq : d.r d.T = Real.log (K*unit p c) := by rw [← e.finish,Real.log_exp]

theorem central : lift p c (σ*(K*unit p c),d.Z) ∈ Γ := by
  have hh := e.arc.orbit _ (right_mem_Icc.mpr e.arc.duration.le)
  rw [point,e.finish] at hh
  exact hh

theorem height_pos : 0 < d.Z :=
  mul_pos (ρp _) (e.arc.positive _ (right_mem_Icc.mpr e.arc.duration.le))

end Passage

structure Family (l : Filter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (σ K : ℝ) (z : ℕ → Point) (d : ℕ → Shot) : Prop where
  seq : Along p Γ c
  le : l ≤ atTop
  wide : 1000000 ≤ K
  passage : ∀ᶠ i in l, Passage (p i) (c i) σ K (Γ i) (z i) (d i)
  far : Tendsto (fun i => unit (p i) (c i) / (σ*x (p i) (c i) (z i))) l (𝓝 0)

theorem Family.long {l : Filter ℕ} {p : ℕ → Params} {c : ℕ → ℝ} {Γ : ℕ → Orbit}
    {σ K : ℝ} {z : ℕ → Point} {d : ℕ → Shot} (e : Family l p c Γ σ K z d) :
    Long l (fun i => coeff (p i) (c i) σ) (fun i => unit (p i) (c i))
      (Shot.T ∘ d) (Shot.r ∘ d) (Shot.w ∘ d) K := by
  refine ⟨e.passage.mono fun _ hi => hi.flight,e.seq.lim.quad.mono_left e.le,?_,
    by linarith only [e.wide],e.passage.mono fun _ hi => hi.finish⟩
  apply e.far.congr'
  filter_upwards [e.passage] with i hi
  rw [comp_apply,v,Real.exp_neg,hi.ξ,div_eq_mul_inv]

end DH5.Line.Lane
end
