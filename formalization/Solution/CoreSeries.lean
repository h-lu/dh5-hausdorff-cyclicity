module

public import Solution.CoreCompact

/-! ### Jointly selected central coefficients, heights and supporting slopes -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

abbrev cfg (p : ℕ → Params) (c : ℕ → ℝ) (i : ℕ) := data (p i) (c i)
abbrev curve (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (i : ℕ) :=
  graph (p i) (c i) (Γ i)
abbrev grad (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (i : ℕ) (t : ℝ) :=
  F (cfg p c i) t (curve p c Γ i t)
abbrev vel (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (i : ℕ) (t : ℝ) :=
  V (cfg p c i) t (curve p c Γ i t)

structure Series (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (b a H : ℝ) (z k : ℝ → ℝ) : Prop where
  seq : Along p Γ c
  le : ↑l ≤ (atTop : Filter ℕ)
  lb : Tendsto (fun i => (cfg p c i).b) l (𝓝 b)
  la : Tendsto (fun i => (cfg p c i).a) l (𝓝 a)
  lH : Tendsto (fun i => (cfg p c i).H) l (𝓝 H)
  lz : ∀ t, Tendsto (fun i => curve p c Γ i t) l (𝓝 (z t))
  lk : ∀ t, Tendsto (fun i => grad p c Γ i t) l (𝓝 (k t))

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}

theorem select_series (e : Along p Γ c) (hl : ↑l ≤ (atTop : Filter ℕ)) :
    ∃ b a H z k, Series l p c Γ b a H z k := by
  have ht : Tendsto id l (atTop : Filter ℕ) := tendsto_id.mono_left hl
  have hn := (e.scales.filter_mono hl).mono fun _ hi => norm hi
  obtain ⟨b,hb⟩ := finite_limit (l := l) (f := fun i => (cfg p c i).b) (hn.mono fun _ h => h.1)
  obtain ⟨a,ha⟩ := finite_limit (l := l) (f := fun i => (cfg p c i).a) (hn.mono fun _ h => h.2.1)
  obtain ⟨H,hH⟩ := finite_limit (l := l) (f := fun i => (cfg p c i).H) (hn.mono fun _ h => h.2.2.1)
  choose z hz using fun t : ℝ => e.height_limit ht (tendsto_const_nhds (x := t))
  choose k hk using fun t : ℝ => e.slope_limit ht (tendsto_const_nhds (x := t))
  exact ⟨b,a,H,z,k,e,hl,hb,ha,hH,hz,hk⟩

namespace Series
variable {b a H : ℝ} {z k : ℝ → ℝ} (e : Series l p c Γ b a H z k)
include e

theorem core (r : ℝ) : ∀ᶠ i in l, At (p i) (c i) (Γ i) r :=
  (e.seq.core r).filter_mono e.le

theorem full : max |b| (max |a| |H|) = 1 :=
  tendsto_nhds_unique_of_eventuallyEq (e.lb.abs.max (e.la.abs.max e.lH.abs))
    tendsto_const_nhds ((e.seq.scales.filter_mono e.le).mono fun _ hi => (norm hi).2.2.2)

theorem nonneg (r : ℝ) : 0 ≤ z r :=
  ge_of_tendsto (e.lz r) ((e.core r).mono fun _ hi => hi.pos.le)

theorem tangent (r t : ℝ) : z r+k r*(t-r) ≤ z t :=
  le_of_tendsto_of_tendsto ((e.lz r).add ((e.lk r).mul_const (t-r))) (e.lz t)
    (((e.core r).and (e.core t)).mono fun _ hi => hi.1.tangent hi.2)

theorem input (K : ℝ) (hK : 1000000 ≤ K) : z (-K) ≤ 2*|H|/K := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [add_comm]
  exact le_of_tendsto_of_tendsto (e.lz _) (((e.lH.abs.const_mul 2).div_const K).const_add δ)
    ((e.seq.inbound hK hδ).filter_mono e.le)

theorem forcing : 0 ≤ H := by
  obtain ⟨d,hd⟩ := e.seq.left (le_refl 1000000) (le_refl 1000000)
  have hs : Lane.Family l p c Γ (-1) 1000000
      (fun i => edge (p i) (c i) (Γ i) 1000000) d :=
    ⟨e.seq,e.le,hd.wide,hd.passage.filter_mono e.le,hd.far.mono_left e.le⟩
  apply hs.long.sign_limit
  simpa [cfg,data,Lane.coeff] using e.lH

end Series

end DH5.Line.Core
end
