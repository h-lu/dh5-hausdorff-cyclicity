module

public import Solution.PatchBounds

/-! ### A criterion for the scalar projection along a family of passages -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

def Control (F : Eqn) (B x : ℝ → ℝ) (T b : ℝ) :=
  ∀ t ∈ Icc 0 T, J F B t (x t) b ∧ Tiny B (x t) (16*b)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} {L : Law E} {p : ι → ℝ → E}
  {b T : ι → ℝ} {x B w : ι → ℝ → ℝ} {F : ι → Eqn}

theorem controls (hb : Tendsto b l (𝓝 0))
    (hh : ∀ᶠ i in l, 0 < b i ∧ ∀ t ∈ Icc 0 (T i),
      |w i t| ≤ (b i)^2*Real.exp (-t/2) ∧ Patch L (p i t) (w i t) (F i) (B i) t (x i t))
    (hl : ∀ u : Ultrafilter (ι × ℝ), Tendsto (@Prod.fst ι ℝ) u l →
      (∀ᶠ z : ι × ℝ in u, z.2 ∈ Icc 0 (T z.1)) → ∃ k : E, Tendsto (uncurry p) u (𝓝 k) ∧
        ContDiffAt ℝ 4 (uncurry L) ((k,0),0) ∧ ∀ r, L (k,0) r = 0) :
    ∀ᶠ i in l, Control (F i) (B i) (x i) (T i) (b i) := by
  apply along_choices (P := fun i t => t ∈ Icc 0 (T i))
  intro u hu hz
  obtain ⟨k,hk,hs,he⟩ := hl u hu hz
  have hp := (hu.eventually hh).and hz
  have hj := local_estimate (f := F ∘ Prod.fst) (g := B ∘ Prod.fst)
    (a := uncurry w) (r := Prod.snd) (y := uncurry x) hs hk (hb.comp hu)
    (hp.mono fun z h => ⟨h.1.1,h.2.1,h.1.2 _ h.2⟩)
  have hr := (hb.comp hu).const_mul (16:ℝ)
  rw [mul_zero] at hr
  have ht := local_tiny (B := B ∘ Prod.fst) (x := uncurry x) hs he hk hr
    (hp.mono fun _ h => (h.1.2 _ h.2).2.base)
  exact hj.and ht

variable {F : Eqn} {B x : ℝ → ℝ} {T b : ℝ} {X : QuadField}
  {Z : ChartMap} {σ : Eqn} {U : Set Point}

theorem Control.result (h : Control F B x T b)
    (hf : Frame X F σ Z U) (ho : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hT : 0 < T) (hb : 0 < b) (hs : b ≤ 1/2097152) (hd : 1/2 ≤ |x T-x 0|)
    (hx : ∀ t ∈ Icc 0 T, (t,x t) ∈ U ∧ 0 < σ t (x t) ∧ HasDerivAt x (F t (x t)) t)
    (hn : F T (x T) ≠ 0) :
    ∃ y τ, Transit x B (deriv B) T b y τ ∧ Route X (Z 0) (fun s => Z s (x T)) (x 0) τ := by
  have hc (s) (hi : s ∈ Icc 0 T) : ContDiffAt ℝ 3 (uncurry F) (s,x s) :=
    (hf.opened.contDiffOn_iff.mp ho (hx _ hi).1).of_le
      (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))
  have hk : ContinuousOn (fun t => deriv (F t) (x t)) (Icc 0 T) := by
    intro t hi
    exact ((partial_smooth (n := 2) (hc t hi)).continuousAt.comp (x := t)
      (f := fun r => (r,x r)) (continuousAt_id.prodMk (hx t hi).2.2.continuousAt)).continuousWithinAt
  have hp (t) (hi : t ∈ Icc 0 T) :
      (∀ᶠ z in 𝓝 (x t), HasDerivAt (F t) (deriv (F t) z) z) ∧
      HasDerivAt (deriv (F t)) (dd (F t) (x t)) (x t) := by
    have hh : C2 (F t) (x t) := (on_slice (hc t hi)).of_le (by norm_num)
    exact ⟨(hh.eventually (by simp)).mono fun _ hz => C2.d hz,hh.dd⟩
  have ht := right_mem_Icc.mpr hT.le
  have he : C2 (fun r => F r (x T)) T :=
    ((hc _ ht).of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)).comp T
      (f := fun r => (r,x T)) (contDiffAt_id.prodMk contDiffAt_const)
  refine produces (h := dd B) hf ho (fun t hi => ⟨(hx t hi).1,(hx t hi).2.1⟩) hk hp he.d hn
    ⟨hT,hb,hs,hd,fun _ hi => (hx _ hi).2.2,?_,?_,(h _ ht).1.2.2.2⟩
  · intro t hi y hy
    exact (h _ hi).2.model (hy.trans (decay_le (by positivity) hi.1))
  intro t hi
  have hh := (h t hi).1
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

end DH5.Track
end
