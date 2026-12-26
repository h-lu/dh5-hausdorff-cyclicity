module

public import Solution.PlaneHit

/-! ### Determinant transport and its logarithmic variation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Plane

open Scalar Variation
variable {L : Law} {x T t : ℝ} {j τ : ℝ → ℝ} {X Y : Eqn} (h : Flow L j x T X Y)

theorem det_step (hf : Smooth L)
    (hc : ContDiffAt ℝ 3 (uncurry X) (t,x)) (hd : ContDiffAt ℝ 3 (uncurry Y) (t,x))
    (ho : ∀ᶠ z in 𝓝 x, Solves L (fun r => X r z) (fun r => Y r z) t) :
    HasDerivAt (fun r => V X r x) (L.fx (X t x) (Y t x)*V X t x +
      L.fy (X t x) (Y t x)*V Y t x) t ∧
    HasDerivAt (fun r => V Y r x) (L.gx (X t x) (Y t x)*V X t x +
      L.gy (X t x) (Y t x)*V Y t x) t ∧
    HasDerivAt (fun r => det L X Y r x)
      (L.trace (X t x) (Y t x)*det L X Y t x) t := by
  have hx : HasDerivAt (X t) (V X t x) x :=
    (Variation.dx (hc.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hy : HasDerivAt (Y t) (V Y t x) x :=
    (Variation.dx (hd.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hv := mixed (hc.of_le (by norm_num)) (ho.mono fun _ hz => hz.1) (hf.df hx hy)
  have hw := mixed (hd.of_le (by norm_num)) (ho.mono fun _ hz => hz.2) (hf.dg hx hy)
  obtain ⟨ht,hu⟩ := ho.self_of_nhds
  refine ⟨hv,hw,?_⟩
  convert! (((hf.df ht hu).mul hw).sub ((hf.dg ht hu).mul hv)) using 1
  unfold det Law.trace
  ring

def logDet (L : Law) (X Y : Eqn) (t x : ℝ) := Real.log (det L X Y t x)

namespace Flow
include h

theorem smooth_det (hf : Smooth L) (hi : t ∈ Icc 0 T) :
    ContDiffAt ℝ 2 (uncurry (det L X Y)) (t,x) := by
  obtain ⟨hc,hd⟩ := h.smooth _ hi
  have he := (hc.prodMk hd).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)
  have hf' := (hf.fst.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).contDiffAt.comp (t,x) he
  have hg' := (hf.snd.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).contDiffAt.comp (t,x) he
  exact (hf'.mul (cont_V (n := 2) hd)).sub (hg'.mul (cont_V (n := 2) hc))

theorem log_step (hf : Smooth L) (hi : t ∈ Icc 0 T) (hn : det L X Y t x ≠ 0) :
    HasDerivAt (fun r => logDet L X Y r x) (L.trace (X t x) (Y t x)) t ∧
    HasDerivAt (fun r => V (logDet L X Y) r x)
      (L.hx (X t x) (Y t x)*V X t x+L.hy (X t x) (Y t x)*V Y t x) t := by
  have hh := h.smooth_det hf hi
  obtain ⟨hc,hd⟩ := h.smooth _ hi
  have ht : ∀ᶠ z in 𝓝 x, HasDerivAt (fun r => logDet L X Y r z)
      (L.trace (X t z) (Y t z)) t := by
    have hz : Tendsto (fun z => (t,z)) (𝓝 x) (𝓝 (t,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hz.eventually (hc.eventually (by simp)),hz.eventually (hd.eventually (by simp)),
      (h.at_time hi).eventually_nhds,hz.eventually (hh.continuousAt.eventually_ne hn)]
      with z h₁ h₂ h₃ h₄
    have hw : det L X Y t z ≠ 0 := h₄
    convert! (det_step hf h₁ h₂ h₃).2.2.log hw using 1
    rw [mul_div_cancel_right₀ _ hw]
  have hx : HasDerivAt (X t) (V X t x) x :=
    (Variation.dx (hc.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hy : HasDerivAt (Y t) (V Y t x) x :=
    (Variation.dx (hd.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  exact ⟨ht.self_of_nhds, mixed (u := logDet L X Y) (hh.log hn) ht (hf.dh hx hy)⟩

end Flow

end DH5.Plane
end
