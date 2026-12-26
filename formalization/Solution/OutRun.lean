module

public import Solution.OutDecay

/-! ### The actual lower orbit stays in the contracting region -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

theorem guard {a b L : ℝ} {z d : ℝ → ℝ}
    (hc : ∀ t ∈ Icc a b, HasDerivAt z (d t) t) (hh : L ≤ z a)
    (hd : ∀ t ∈ Icc a b, z t = L → 0 < d t) :
    ∀ t ∈ Icc a b, L ≤ z t := by
  have hu : ContinuousOn z (Icc a b) := fun _ h => (hc _ h).continuousAt.continuousWithinAt
  have ht : Icc a b ⊆ {t | L ≤ z t} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · rw [inter_comm]; exact hu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    · exact hh
    rintro t ⟨hl,ht⟩
    have hi : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
    rcases (show L ≤ z t from hl).eq_or_lt with he|he
    · exact (after_pos (hc _ hi) (hd _ hi he.symm)).mono fun _ h => (he.trans_lt h).le
    exact ((hc _ hi).continuousAt.tendsto.eventually_const_lt he).filter_mono
      nhdsWithin_le_nhds |>.mono fun _ h => h.le
  exact fun _ h => ht h

structure Run (p : Params) (c : ℝ) (Γ : Orbit) (ω a b : ℝ) : Prop where
  span : a < b
  stage : ∀ t ∈ Icc a b, At p c Γ t
  thin : ∀ t ∈ Icc a b, Thin (coeff p c 1) (unit p c) (tol ω) t
  band : ∀ t ∈ Icc a b, Band (coeff p c 1) ω t (graph p c Γ t)
  endpt : graph p c Γ b = slant ω (h p c) b

variable {p : Params} {c ω s t : ℝ} {Γ : Orbit}

theorem band (hω : 0 < ω) (hu : ω ≤ tiny)
    (hf : |f p c-1| ≤ tol ω) (hb : |B p c-2| ≤ tol ω) (hc : |C p c+1| ≤ tol ω)
    (he : Thin (coeff p c 1) (unit p c) (tol ω) t)
    {w : ℝ} (hw : w ∈ Icc (ω/2) 4) (hh : ρ t*w ≤ 1+ω*(Real.exp t+1)) :
    Band (coeff p c 1) ω t w := by
  have hm := mp t
  have ht := ml t
  refine ⟨hω,hu,hw,hh,he.P.1,he.H.1.trans (sq_le he.eta.le
    (he.size.trans (by norm_num))),?_,?_,(he.basic.Q t).1,(he.basic.R t).1⟩
  · have h₁ := (mul_le_of_le_one_right (abs_nonneg (B p c-2)) ht).trans hb
    have h₂ := (mul_le_of_le_one_right (abs_nonneg (f p c-1)) ht).trans hf
    rw [← abs_of_pos hm,← abs_mul] at h₁ h₂
    dsimp [Q,coeff]
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hf).1,(abs_le.mp hf).2,
      (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  dsimp [Lane.R,coeff]
  rw [← add_one_mul,abs_mul,abs_of_nonneg (sq_nonneg (m t))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hm.le ht)).trans hc

theorem tol_le (hω : 0 < ω) (hu : ω ≤ tiny) : tol ω ≤ tiny := by
  have hh := pow_le_one₀ hω.le (hu.trans (by norm_num [tiny])) (n := 2)
  unfold tol tiny
  linarith only [hh]

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}
variable {W : ℝ}

theorem Start.actual (e : Start l P r Ω M R M⁻¹ a)
    (hs : ∀ᶠ i in l, unit (P i) (r i)/Real.exp (a i) ≤ tol M⁻¹) :
    ∀ᶠ i in l, Run (P i) (r i) (Ω i) M⁻¹ (a i) (finish P r Ω M i) := by
  have ht : 0 < tol M⁻¹ := by have := e.α; unfold tol; positivity
  have he := e.seq.lim
  have hf := (he.normal.sub_const 1).abs
  have hb := (he.cross.sub_const 2).abs
  have hc := (he.pure.add_const 1).abs
  rw [sub_self,abs_zero] at hf hb
  rw [neg_add_cancel,abs_zero] at hc
  filter_upwards [hs,e.launch,e.endpt,e.seq.scales.filter_mono e.le,
    (hf.eventually_lt_const ht).filter_mono e.le,(hb.eventually_lt_const ht).filter_mono e.le,
    (hc.eventually_lt_const ht).filter_mono e.le,
    (he.quad.abs.eventually_lt_const (by simpa using ht : |(0:ℝ)|<tol M⁻¹)).filter_mono e.le,
    (he.height.eventually_lt_const one_pos).filter_mono e.le] with i hi hu hv h₁ h₂ h₃ h₄ h₅ h₆
  let I := Icc (a i) (finish P r Ω M i)
  let z := curve P r Ω i
  have hh (t) (hw : t ∈ I) := hv.1.interval hu.2.1 hw
  have h₇ : Thin (coeff (P i) (r i) 1) (unit (P i) (r i)) (tol M⁻¹) (a i) :=
    ⟨of_scale h₁ (by norm_num),by rwa [v,Real.exp_neg,← div_eq_mul_inv],h₅.le,
      tol_le e.α e.toPort.narrow⟩
  have hm (t) (hw : t ∈ I) (hz : z t ∈ Icc (M⁻¹/2) 4) :
      Band (coeff (P i) (r i) 1) M⁻¹ t (z t) := by
    apply band e.α e.toPort.narrow h₂.le h₃.le h₄.le (h₇.higher hw.1) hz
    exact ((hh t hw).chord hu.2.1 hv.1 hw hu.2.2.2 hv.2.le).trans
      (by gcongr; exact e.α.le)
  have hd := fun t hw => (hh t hw).ode
  have hl : M⁻¹/2 ≤ 4 := by linarith only [e.toPort.narrow.trans (by norm_num [tiny] : tiny ≤ 1)]
  have h₈ := guard hd ((half_lt_self e.α).le.trans hu.2.2.1.1)
    (fun t h ht => (hm t h (show graph (P i) (r i) (Ω i) t ∈ _ from ⟨ht.ge,ht.trans_le hl⟩)).bottom ht)
  have h₉ := guard (z := fun t => -z t)
    (d := fun t => -F (coeff (P i) (r i) 1) t (z t))
    (fun t hw => (hd t hw).neg) (neg_le_neg (hu.2.2.1.2.trans (by norm_num : (3:ℝ) ≤ 4)))
    (fun t h ht => neg_pos.mpr ((hm t h ⟨h₈ t h,(neg_injective ht).le⟩).top (neg_injective ht)))
  exact ⟨hu.1,hh,fun _ hw => h₇.higher hw.1,
    fun t hw => hm t hw ⟨h₈ _ hw,neg_le_neg_iff.mp (h₉ _ hw)⟩,hv.2⟩

end DH5.Line.Outward
end
