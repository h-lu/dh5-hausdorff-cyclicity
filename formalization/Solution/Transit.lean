module

public import Solution.Slow

/-! ### A projected clock for the actual hitting map -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar intervalIntegral

def velocity (τ : ℝ → ℝ) (a : ℝ) := -(deriv τ a)⁻¹

def tilt (τ : ℝ → ℝ) (a : ℝ) := dd τ a * velocity τ a ^ 2

theorem velocity_d {τ : ℝ → ℝ} {a : ℝ} (hc : C2 τ a) (hn : deriv τ a ≠ 0) :
    HasDerivAt (velocity τ) (tilt τ a) a := by
  convert! (hc.dd.inv hn).neg using 1
  dsimp only [tilt,velocity]
  field_simp

structure Transit (x B g : ℝ → ℝ) (T b : ℝ) (y τ : ℝ → ℝ) : Prop
    extends Projection x B g T b y where
  smooth : C2 τ (x 0)
  end_eq : τ (x 0) = T
  rate : |velocity τ (x 0)/B (y 0)-1| ≤ 1048576*b
  curvature : |(tilt τ (x 0)-g (y 0))/B (y 0)| ≤ 17825792*b
  integral : (∫ t in y 0..x T, 1/B t) = T

variable {x B g h y τ : ℝ → ℝ} {T b d : ℝ}

theorem Projection.formula (p : Projection x B g T b y)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt B (g (y t)) (y t)) :
    (∫ t in y 0..x T, 1/B t) = T := by
  have hi : uIcc 0 T = Icc 0 T := uIcc_of_le p.time.le
  have hh : ContinuousOn (fun t => 1/B t) (y '' uIcc 0 T) := by
    rw [hi]
    rintro _ ⟨t,ht,rfl⟩
    exact (continuousAt_const.div (hf t ht).continuousAt (p.ne _ ht)).continuousWithinAt
  have hj : ∀ t ∈ uIcc 0 T, HasDerivAt y ((B ∘ y) t) t := hi.symm ▸ p.ode
  have hk : ContinuousOn (B ∘ y) (uIcc 0 T) := by
    rw [hi]; exact fun t ht => (p.speed _ ht).continuousAt.continuousWithinAt
  rw [← p.last,← integral_comp_mul_deriv' hj hk hh]
  calc
    _ = ∫ _t in (0:ℝ)..T, (1:ℝ) := integral_congr fun t ht =>
      div_mul_cancel₀ _ (p.ne t (hi ▸ ht))
    _ = T := by simp

theorem Projection.between (p : Projection x B g T b y) {s : ℝ}
    (hs : s ∈ uIcc (y 0) (x T)) :
    0 < B s * (x T - y 0) ∧ Real.exp (-T/16) ≤ 128*|B s| := by
  rw [← p.last] at hs ⊢
  have hc : ContinuousOn y (uIcc 0 T) := by
    rw [uIcc_of_le p.time.le]; exact fun t ht => (p.ode _ ht).continuousAt.continuousWithinAt
  obtain ⟨t,ht,rfl⟩ := intermediate_value_uIcc hc hs
  rw [uIcc_of_le p.time.le] at ht
  exact ⟨p.oriented _ ht,p.floor _ ht⟩

variable {F G H φ : Eqn} {U : Set Point} {X : QuadField} {σ : Eqn} {Z : ChartMap}

theorem produces (hf : Frame X F σ Z U) (ho : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hx : ∀ t ∈ Icc 0 T, (t,x t) ∈ U ∧ 0 < σ t (x t))
    (hG : ContinuousOn (fun t => G t (x t)) (Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, (∀ᶠ z in 𝓝 (x t), HasDerivAt (F t) (G t z) z) ∧
      HasDerivAt (G t) (H t (x t)) (x t))
    (he : HasDerivAt (fun r => F r (x T)) d T)
    (hn : F T (x T) ≠ 0)
    (m : Slow x (fun t => F t (x t)) (fun t => G t (x t)) (fun t => H t (x t)) B g h T b d) :
    ∃ y τ, Transit x B g T b y τ ∧ Route X (Z 0) (fun s => Z s (x T)) (x 0) τ := by
  have hi := uIcc_of_le m.time.le
  have hr : Trace U F (min 0 T) (max 0 T) x := by
    rw [min_eq_left m.time.le,max_eq_right m.time.le]
    exact fun t ht => ⟨(hx _ ht).1,m.ode _ ht⟩
  obtain ⟨φ,hφ,hpath⟩ := hr.visit hf.opened ho
  have hz := hpath T right_mem_uIcc
  obtain ⟨τ,ht⟩ := hφ.arrive (by rwa [hz])
  have h₁ : Partials F G H 0 T (x 0) φ := by
    constructor <;> intro t h' <;> rw [hpath t h']
    · exact (hp t (hi ▸ h')).1
    exact (hp t (hi ▸ h')).2
  have h₂ : ContinuousOn (fun t => G t (φ t (x 0))) (uIcc 0 T) :=
    (show ContinuousOn (fun t => G t (x t)) (uIcc 0 T) by rwa [hi]).congr
      (fun t hh => by rw [hpath t hh])
  obtain ⟨u,v,hu,hv,hw⟩ := hφ.response ht h₁ m.time (by rwa [hz]) h₂ (w := d) (by rwa [hz])
  rw [hz] at hu
  have hs : Response (fun t => G t (x t)) (fun t => H t (x t)) T
      (F T (x T)) (G T (x T)-d/F T (x T)) u v := by
    refine ⟨fun t h' => ?_,fun t h' => ?_,hu.last,hu.final⟩
    · rw [← hpath t (hi.symm ▸ h')]; exact hu.speed _ h'
    rw [← hpath t (hi.symm ▸ h')]; exact hu.slope _ h'
  have hv' : velocity τ (x 0) = u 0 := by
    have hd := left_ne_zero_of_mul (hv.trans_ne (by norm_num))
    apply mul_left_cancel₀ hd
    rw [hv,velocity,mul_neg,mul_inv_cancel₀ hd]
  obtain ⟨y,p⟩ := m.project
  have hq := m.compare p hs
  refine ⟨y,τ,⟨p,ht.1,ht.2.1,?_,?_,p.formula (fun _ h' =>
    (m.diff _ h' _ (p.near _ h')).2.1)⟩,?_⟩
  · rw [hv']
    exact hq.speed_bound.trans (by linarith)
  · rw [tilt,hv',hw]
    exact hq.curvature.trans (by linarith)
  rw [← hz]
  apply hf.moving hφ ht
  · intro t h'; rw [hpath _ h']; exact (hx _ (hi ▸ h')).1
  intro t h'; rw [hpath _ h',sub_zero]; exact mul_pos m.time (hx _ (hi ▸ h')).2

end DH5.Track
end
