module

public import Solution.WindowLiftFrame

/-! ### Projective root control and simultaneous selection of a sample -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {X : ℕ → QuadField} {m : ℕ → Point} {C : ℕ → Orbit} {p : ℕ → Params}
    {B : ℕ → Basis2} {β : ℕ → ℝ} {q : ℝ}

theorem root_transfer (p : ℕ → Params) (y : ℕ → ℝ) :
    (model p).H.ev (seq y) = seq fun i => H (p i) (y i) := by
  simp_rw [H_cubic]
  change seq (fun i => -(p i).a₀*1^3+(1-(p i).a₁+(p i).ε^2*(p i).a₀)*1^2*y i+
    ((p i).ε^2*(p i).a₁-(p i).δ-(p i).a₂)*1*y i^2+
      ((p i).ε^2-(p i).δ+(p i).ε^2*(p i).a₂)*y i^3) = _
  simp only [one_pow,mul_one,cubic]

theorem roots (h : Sequence p C q) : (model p).RealRoots := by
  obtain ⟨D,_,hu⟩ := Pre.good_tail h.norm (fun i => ⟨_,h.orbit i⟩)
  obtain ⟨y,hy⟩ := select_tail (hu.mono fun _ hi => hi.root_H)
  refine ⟨seq_ne (f := fun i => (p i).ε^2-(p i).δ+(p i).ε^2*(p i).a₂)
    (h.roots.1.mono fun _ hi => hi.2),⟨seq y,?_⟩,?_⟩
  · rw [root_transfer]
    exact seq_eq (hy.mono fun _ hi => hi.1)
  intro t ht
  obtain ⟨z,rfl⟩ := Hyperreal.ofSeq_surjective t
  rw [show Hyperreal.ofSeq z = seq z from rfl,root_transfer] at ht
  have hh : ∀ᶠ i in hyperfilter ℕ, H (p i) (z i) = 0 := Germ.coe_eq.mp ht
  apply Bdd.of_le (K := 3)
  apply (Hyperreal.ofSeq_le_ofSeq (f := fun i => |z i|) (g := fun _ => 3)).mpr
  filter_upwards [hh,(h.roots.2 1 one_pos).filter_mono Nat.hyperfilter_le_atTop] with i hi hj
  exact hj.2.slope_H hi

theorem model_close (h : Sequence p C q) (he : q = 0 ∨ q = 1) :
    (model p).Close q := by
  obtain ⟨ha,hc,hd⟩ := h.limit he
  have ht := h.norm.2.1.pow 2
  rw [zero_pow (by decide)] at ht
  exact ⟨seq_lim ht,seq_pos (Eventually.of_forall fun i => sq_pos_of_pos (h.norm.1 i)),
    seq_lim ha,seq_lim h.coeff,seq_lim hc,seq_lim hd⟩

abbrev spin (X : ℕ → QuadField) (β : ℕ → ℝ) := fun i => rotate (X i) (β i)
abbrev cos (β : ℕ → ℝ) := seq fun i => Real.cos (β i)
abbrev sin (β : ℕ → ℝ) := seq fun i => Real.sin (β i)

theorem rotated_limit (hx : Tendsto X atTop (𝓝 base)) (hb : Tendsto β atTop (𝓝 0)) :
    Tendsto (spin X β) atTop (𝓝 base) := by
  simpa [Function.comp_def] using! (rotate_cont.tendsto _).comp (hx.prodMk_nhds hb)

theorem sample (hx : Tendsto X atTop (𝓝 base)) (hm : Tendsto m atTop (𝓝 m₀))
    (hb : Tendsto β atTop (𝓝 0)) (hr : ∀ i, Reduction (spin X β i) (m i) (C i) (p i) (B i))
    (hp : (model p).Close q) :
    Sample (phys X m) (model p) (axes B) (rate (spin X β) m) (cos β) (sin β) q := by
  have hc : Lim (cos β) 1 := seq_lim (by simpa using! Real.continuous_cos.continuousAt.tendsto.comp hb)
  have hs : Lim (sin β) 0 := seq_lim (by simpa using! Real.continuous_sin.continuousAt.tendsto.comp hb)
  have h := phys_lim hx hm
  have hf := lift_frame hr
  rw [phys_rot] at hf
  exact ⟨⟨hf,h.rot hc hs,hp,rate_lim (rotated_limit hx hb) hm⟩,h,hc,hs,
    seq_eq (Eventually.of_forall fun i => Real.cos_sq_add_sin_sq (β i))⟩

end DH5.Window
end
