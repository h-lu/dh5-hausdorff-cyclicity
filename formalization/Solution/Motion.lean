module

public import Solution.ZeroFlat

/-! ### Realization of the initial velocity by a terminal variational solution -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar Variation

structure Motion (F : Eqn) (x : ℝ → ℝ) (T : ℝ) (w : ℝ → ℝ) : Prop where
  ode : ∀ t ∈ Icc 0 T, HasDerivAt w (deriv (F t) (x t)*w t) t
  last : w T = F T (x T)

variable {F σ : Eqn} {x y : ℝ → ℝ} {T b : ℝ} {X : QuadField}
  {U : Set Point} {Z : ChartMap} {B : ℝ → ℝ}

theorem motion (hf : Frame X F σ Z U) (ho : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hT : 0 < T)
    (hx : ∀ t ∈ Icc 0 T, (t,x t) ∈ U ∧ 0 < σ t (x t) ∧ HasDerivAt x (F t (x t)) t)
    (hn : F T (x T) ≠ 0) :
    ∃ τ w, τ (x 0) = T ∧ Route X (Z 0) (fun t => Z t (x T)) (x 0) τ ∧
      Motion F x T w ∧ velocity τ (x 0) = w 0 := by
  have hi := uIcc_of_le hT.le
  have hr : Trace U F (min 0 T) (max 0 T) x := by
    rw [min_eq_left hT.le,max_eq_right hT.le]
    exact fun t ht => ⟨(hx _ ht).1,(hx _ ht).2.2⟩
  obtain ⟨φ,hφ,hpath⟩ := hr.visit hf.opened ho
  have hz := hpath T right_mem_uIcc
  obtain ⟨τ,ht⟩ := hφ.arrive (by rwa [hz])
  have hc (s) (hs : s ∈ uIcc 0 T) : ContDiffAt ℝ 3 (uncurry F) (s,x s) :=
    (hf.opened.contDiffOn_iff.mp ho (hx _ (hi ▸ hs)).1).of_le
      (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  have hp : Partials F (fun t => deriv (F t)) (fun t => dd (F t)) 0 T (x 0) φ := by
    constructor <;> intro t hs <;> rw [hpath t hs]
    · have hh : C2 (F t) (x t) := (on_slice (hc t hs)).of_le (by norm_num)
      exact (hh.eventually (by simp)).mono fun _ hh' => C2.d hh'
    exact C2.dd ((on_slice (hc t hs)).of_le (by norm_num))
  have hk : ContinuousOn (fun t => deriv (F t) (φ t (x 0))) (uIcc 0 T) := by
    apply ContinuousOn.congr (f := fun t => deriv (F t) (x t)) _ (fun t hs => by rw [hpath _ hs])
    intro t hs
    exact ((partial_smooth (n := 2) (hc t hs)).continuousAt.comp (x := t)
      (f := fun r => (r,x r)) (continuousAt_id.prodMk (hx t (hi ▸ hs)).2.2.continuousAt)).continuousWithinAt
  have hd := left_ne_zero_of_mul ((hφ.first ht).trans_ne
    (neg_ne_zero.mpr (hφ.d_pos hp hk right_mem_uIcc).ne'))
  refine ⟨τ,fun t => -(V φ t (x 0))/deriv τ (x 0),ht.2.1,?_,⟨?_,?_⟩,?_⟩
  · rw [← hz]
    apply hf.moving hφ ht
    · intro t hs; rw [hpath _ hs]; exact (hx _ (hi ▸ hs)).1
    intro t hs; rw [hpath _ hs,sub_zero]; exact mul_pos hT (hx _ (hi ▸ hs)).2.1
  · intro t hs
    rw [← hi] at hs
    convert! (hφ.d_ode hp hs).neg.div_const (deriv τ (x 0)) using 1
    rw [hpath _ hs]; ring
  · rw [← hz,← hφ.first ht,mul_div_cancel_left₀ _ hd]
  dsimp only
  rw [hφ.d_start,velocity,neg_div,one_div]

theorem Projection.terminal_error (ph : Projection x B (deriv B) T b y) (hb : 0 < b)
    (hc : Control F B x T b) :
    |F T (x T)/B (y T)-1| ≤ decay (128*b) T := by
  have ht := right_mem_Icc.mpr ph.time.le
  have hn := ph.ne _ ht
  change B (y T) ≠ 0 at hn
  have hh := (hc _ ht).1.1
  rw [← ph.last] at *
  rw [show F T (y T) / B (y T)-1 = (F T (y T)-B (y T))/B (y T) by
    rw [sub_div,div_self hn],abs_div,div_le_iff₀ (abs_pos.mpr hn),decay_mul]
  exact hh.trans (fast_one hb.le ph.time.le (ph.floor _ ht))

end DH5.Track
end
