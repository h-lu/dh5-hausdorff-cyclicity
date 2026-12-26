module

public import Solution.WindowScaleLift

/-! ### Each nonattracting orbit satisfies one of the angular tests -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

variable {X : ℕ → QuadField} {m : ℕ → Point} {C : ℕ → Orbit} {p : ℕ → Params}
    {B : ℕ → Basis2} {β : ℕ → ℝ} {q : ℝ}
variable {d : ℕ → ℝ} {ξ : ℝ}

abbrev tangent (β : ℕ → ℝ) := sin β/cos β

structure Trial (Y : QuadField) (a : Point) (Γ : Orbit) (u : Params) (L : Basis2) : Prop
    extends Reduction Y a Γ u L where
  high : 1 ≤ floquetMultiplier Y Γ

theorem test (hx : Tendsto X atTop (𝓝 base)) (hm : Tendsto m atTop (𝓝 m₀))
    (hb : Tendsto β atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝[>] 0)) (hξ : 0 < ξ)
    (ht : ∀ i, Trial (spin X β i) (m i) (C i) (p i) (B i))
    (hq : Tendsto (fun i => (p i).a₁) atTop (𝓝 q))
    (hw : ∀ᶠ i in atTop, -Real.pi+ξ ≤ ratio (spin X β i) (m i)*Real.log (d i)) :
    First (phys X m) (seq d) (tangent β) ∨ Second (phys X m) (seq d) (tangent β) := by
  let Γ := fun i => pull (m i) (B i) (C i)
  have he (i : ℕ) : ratio (spin X β i) (m i) = (p i).ε := ratio_eq (ht i).spec
  have hp : normalized p := ⟨fun i => (ht i).spec.2.2.1,
    (ratio_tends (rotated_limit hx hb) hm).congr he,
    10,by norm_num,Eventually.of_forall fun i => (ht i).bounds⟩
  have hε : Tendsto (fun i => (p i).ε) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp.2.1,Eventually.of_forall hp.1⟩
  have ho : Sequence p Γ q := ⟨hp,fun i => (ht i).mark,hq⟩
  have hh : Line.High p Γ := fun i => (ht i).mult ▸ (ht i).high
  have hs := sample hx hm hb (fun i => (ht i).toReduction) (model_close ho (ho.endpoint hh))
  have hd₀ := (tendsto_nhdsWithin_iff.mp hd).2
  simp_rw [he] at hw
  rcases (line_tests p Γ q hp hq fun i => ⟨ho.orbit i,hh i⟩).1 with
      ⟨rfl,r,hr,K,hk,hg⟩|⟨rfl,r,hr,hg,hl⟩
  · have hh := tiny_exp (g := fun i => G (p i) (r i)) hε hd₀ hk hξ hw
      (hg.mono fun _ hi => hi.2.2.2.2.2.2)
    apply Or.inl
    refine hs.first (roots ho) (r := seq r) (by simpa using seq_lim hr) hh ?_
    rw [model_L]
    exact seq_eq (hg.mono fun _ hi => hi.2.1)
  have h₀ := hg.mono fun _ hi => And.intro hi.1 (And.intro hi.2.2.2.2.1 hi.2.2.2.2.2.2)
  have hc := control ho hr h₀
  have hh := tiny_relative (g := fun i => h (p i) (r i)) (m := mass p r) hε hd₀
    (h₀.mono fun _ hi => hi.2.2) (hg.mono fun _ hi => hi.2.2.2.2.2.1.ne) hw hl
  have h₁ : Lim (seq r) (1-1) := by simpa using seq_lim hr
  apply Or.inr
  refine hs.second h₁ (seq_eq (h₀.mono fun _ hi => hi.1)) hc.1
    (seq_pos (h₀.mono fun _ hi => hi.2.2)).ne' hc.2 (seq_pos hd₀).ne'
    (seq_lim (tendsto_nhdsWithin_iff.mp hd).1).bdd ?_
  have hu := hs.model.D h₁
  rw [← model_h,Model.h] at hh
  have hf := hh.mul hu.bdd
  rwa [div_mul_cancel₀ _ (hu.ne one_ne_zero)] at hf

end DH5.Window
end
