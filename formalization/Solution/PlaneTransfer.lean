module

public import Solution.PlanePassage

/-! ### A physical transition with its full variational data -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Plane

open Scalar Variation

variable {L : Law} {j r w : ℝ → ℝ} {T l u : ℝ} {Z : ChartMap} {σ : Eqn} {P : QuadField}

theorem transfer (hf : Smooth L) (hj : ContDiffAt ℝ 3 j (r 0)) (he : w 0 = j (r 0))
    (hl : l < 0) (hu : T < u) (ht : 0 < T) (h : ∀ t ∈ Icc l u, Solves L r w t)
    (hs : initial L j (r 0) ≠ 0) (hn : L.f (r T) (w T) ≠ 0) (hp : Frame L P Z σ) :
    ∃ a b v f, Result L T j r w a b v f ∧ Route P (fun z => Z z (j z)) (Z (r T)) (r 0) f := by
  obtain ⟨X,Y,hφ,hv⟩ := family hf hj he hl hu ht h
  have hi := right_mem_Icc.mpr ht.le
  have hn' := hn
  rw [← (hv T hi).1,← (hv T hi).2] at hn'
  obtain ⟨τ,hτ⟩ := hφ.arrive ht hn'
  have hd (t) (hi : t ∈ Icc 0 T) : det L X Y t (r 0) ≠ 0 := by
    rw [hφ.transport hf hi]
    exact mul_ne_zero (Real.exp_pos _).ne' hs
  let a := fun t => V X t (r 0)
  let b := fun t => V Y t (r 0)
  let v := fun t => V (logDet L X Y) t (r 0)
  have hh : Response L T r w a b v := by
    have hh (t) (hi : t ∈ Icc 0 T) :=
      det_step hf (hφ.smooth _ hi).1 (hφ.smooth _ hi).2 (hφ.at_time hi)
    constructor
    · intro t hi; rw [← (hv _ hi).1,← (hv _ hi).2]; exact (hh t hi).1
    · intro t hi; rw [← (hv _ hi).1,← (hv _ hi).2]; exact (hh t hi).2.1
    intro t hi; rw [← (hv _ hi).1,← (hv _ hi).2]
    exact (hφ.log_step hf hi (hd t hi)).2
  obtain ⟨ha,hb⟩ := hφ.first ht hτ
  have heq : deriv τ (r 0) = -a T/L.f (X T (r 0)) (Y T (r 0)) := by
    rw [eq_div_iff hn',mul_comm]; exact eq_neg_of_add_eq_zero_left ha
  refine ⟨a,b,v,terminal Y τ,⟨hh,?_,?_,hφ.start_log hf ht hs,?_,?_,?_,?_⟩,?_⟩
  · have hx : X 0 =ᶠ[𝓝 (r 0)] fun z => z := hφ.start.mono fun _ hz => hz.1
    exact hx.deriv_eq.trans (hasDerivAt_id' _).deriv
  · exact (show Y 0 =ᶠ[𝓝 (r 0)] j from hφ.start.mono fun _ hz => hz.2).deriv_eq
  · rw [terminal,hτ.2.1]; exact (hv T hi).2
  · intro t ht'
    have ht'' := hφ.transport hf ht'
    have he' : (∫ s in (0:ℝ)..t, L.trace (X s (r 0)) (Y s (r 0))) =
        ∫ s in (0:ℝ)..t, L.trace (r s) (w s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht'.1]
      intro s hi'
      obtain ⟨h₁,h₂⟩ := hv s ⟨hi'.1,hi'.2.trans ht'.2⟩
      dsimp only
      rw [h₁,h₂]
    rw [he',det,(hv t ht').1,(hv t ht').2] at ht''
    exact ht''
  · rw [det,(hv T hi).1,(hv T hi).2] at hb
    exact hb
  · have hj := hφ.end_log hf ht hτ (hd T hi) hn'
    rw [heq,(hv T hi).1,(hv T hi).2] at hj
    exact hj
  rw [← (hv T hi).1]
  exact hφ.route hp ht hτ

end DH5.Plane
end
