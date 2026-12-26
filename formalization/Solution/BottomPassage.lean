module

public import Solution.BottomDistortion
public import Solution.Passage

/-! ### The actual map between lower sections and its two derivatives -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Bottom

structure Passage (p : Params) (C : Orbit) (φ : Scalar.Eqn) : Prop
    extends Scalar.Passage (F p) (-a) a (W C (-a)) φ where
  ref : ∀ t ∈ uIcc (-a) a, φ t (W C (-a)) = W C t

variable {p : Params} {C : Orbit} {φ : Scalar.Eqn}

theorem exists_passage (h : marked (normalField p) 0 C) : ∃ φ, Passage p C φ := by
  let U := {z : Point | 0 < z.2 ∧ 0 < speed p z.1 z.2}
  have hc (z : Point) (hz : 0 < z.2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Point => speed p q.1 q.2) z := by
    have hn := hz.ne'
    unfold speed g
    fun_prop
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact ((continuous_snd.tendsto z).eventually_const_lt hz.1).and
      ((hc z hz.1).continuousAt.tendsto.eventually_const_lt hz.2)
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (F p)) U := by
    apply ho.contDiffOn_iff.mpr
    intro z hz
    apply ContDiffAt.div _ (hc z hz.1) hz.2.ne'
    unfold f; fun_prop
  obtain ⟨ψ,hψ,he⟩ := Scalar.exists_passage (-a) a ho hf
    (fun t => ⟨pos h.2 t,speed_pos h t⟩) (deriv h)
  exact ⟨ψ,hψ,he⟩

theorem cont_FWW' (h : marked (normalField p) 0 C) :
    Continuous (fun t => FWW p t (W C t)) := by
  have hc := (envelope h).continuous
  have h₂ := cont_FW h
  have h₃ := cont_F h
  have hn₂ (t) := pow_ne_zero 2 (pos h.2 t).ne'
  have hn₃ (t) := pow_ne_zero 3 (pos h.2 t).ne'
  apply Continuous.div _ (cont_speed h) (fun t => (speed_pos h t).ne')
  unfold g; fun_prop

namespace Passage
variable (h : Passage p C φ) (hc : marked (normalField p) 0 C)
include h hc

theorem partials : Scalar.Partials (F p) (FW p) (FWW p) (-a) a (W C (-a)) φ := by
  constructor
  · intro t ht
    rw [h.ref t ht]
    have hh := (speed_deriv p t (pos hc.2 t)).continuousAt.tendsto
    filter_upwards [eventually_gt_nhds (pos hc.2 t),hh.eventually_const_lt (speed_pos hc t)]
      with z hz hs
    exact F_deriv hz hs
  intro t ht
  rw [h.ref t ht]
  exact FW_deriv (pos hc.2 t) (speed_pos hc t)

theorem first {t : ℝ} (ht : t ∈ uIcc (-a) a) :
    _root_.deriv (φ t) (W C (-a)) = var p C t := by
  have hh : ContinuousOn (fun r => FW p r (φ r (W C (-a)))) (uIcc (-a) a) :=
    (cont_FW hc).continuousOn.congr (fun r hr => by rw [h.ref r hr])
  rw [show _root_.deriv (φ t) _ = _ from h.d_eq (h.partials hc) hh ht,var]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [h.ref r (uIcc_subset_uIcc_left ht hr)]

theorem second :
    iteratedDeriv 2 (φ a) (W C (-a))/_root_.deriv (φ a) (W C (-a)) = distortion p C := by
  have h₁ : ContinuousOn (fun r => FW p r (φ r (W C (-a)))) (uIcc (-a) a) :=
    (cont_FW hc).continuousOn.congr (fun r hr => by rw [h.ref r hr])
  have h₂ : ContinuousOn (fun r => FWW p r (φ r (W C (-a)))) (uIcc (-a) a) :=
    (cont_FWW' hc).continuousOn.congr (fun r hr => by rw [h.ref r hr])
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  refine (h.dd_eq (h.partials hc) h₁ h₂).trans ?_
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only [var]
  rw [h.ref t ht]
  congr 2
  apply intervalIntegral.integral_congr
  intro r hr
  simp only [h.ref r (uIcc_subset_uIcc_left ht hr)]

end Passage
end DH5.Bottom
end
