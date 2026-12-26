module

public import Solution.LaneStrip

/-! ### Confinement, duration and height on a passage toward the core -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def tiny : ℝ := 1/1000000

structure Flight (q : Data) (u T : ℝ) (r w : ℝ → ℝ) : Prop where
  duration : 0 < T
  end_min : ∀ t ∈ Icc 0 T, r T ≤ r t
  solves : ∀ t ∈ Icc 0 T, Plane.Solves (law q) r w t
  strip : ∀ t ∈ Icc 0 T, Strip q u tiny (r t) (w t)

variable {p : Params} {c σ u T t : ℝ} {Γ : Orbit} {r w : ℝ → ℝ} {q : Data}

namespace Arc
variable (e : Arc p c σ T Γ r w)
include e

theorem solves (ht : t ∈ Icc 0 T) : Plane.Solves (law (coeff p c σ)) r w t := by
  obtain ⟨_,_,ha,hb,hd⟩ := e.equation
  exact hd _ ⟨ha.le.trans ht.1,ht.2.trans hb.le⟩

theorem last (ht : t ∈ Icc 0 T) : r T ≤ r t := by
  rcases ht.2.eq_or_lt with he|he
  · exact ge_of_eq (congrArg r he)
  exact (e.earlier t ⟨ht.1,he⟩).le

theorem flight (he : Thin (coeff p c σ) u tiny (r T)) (h₀ : w 0 ≤ 2*tiny) :
    Flight (coeff p c σ) u T r w := by
  refine ⟨e.duration,fun _ ht => e.last ht,fun _ ht => e.solves ht,?_⟩
  intro t ht
  refine ⟨he.higher (e.last ht),e.positive t ht,?_⟩
  suffices -(2*tiny) ≤ -w t from neg_le_neg_iff.mp this
  have hw : ContinuousOn (fun s => -w s) (Icc 0 t) := fun s hs =>
    (e.solves ⟨hs.1,hs.2.trans ht.2⟩).2.neg.continuousAt.continuousWithinAt
  have hh : Icc 0 t ⊆ {s | -(2*tiny) ≤ -w s} := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · rw [inter_comm]; exact hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    · exact neg_le_neg h₀
    rintro s ⟨h',hs⟩
    have hm : s ∈ Icc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
    rcases (show -(2*tiny) ≤ -w s from h').eq_or_lt with ha|ha
    · have hk : Strip (coeff p c σ) u tiny (r s) (w s) :=
        ⟨he.higher (e.last hm),e.positive _ hm,neg_le_neg_iff.mp ha.le⟩
      have hp : 0 < -W (coeff p c σ) (r s) (w s) := by
        have hv := hk.release
        unfold tiny at ha hv
        linarith only [ha,hv]
      exact (after_pos (e.solves hm).2.neg hp).mono fun _ h => (ha.trans_lt h).le
    exact ((e.solves hm).2.neg.continuousAt.continuousWithinAt (s := Ioi s)).tendsto.eventually_const_lt
      ha |>.mono fun _ h => h.le
  exact hh (right_mem_Icc.mpr ht.1)

end Arc

namespace Flight
variable (e : Flight q u T r w)
include e

theorem dr (ht : t ∈ Icc 0 T) : HasDerivAt r (-V q (r t) (w t)) t := (e.solves _ ht).1
theorem dw (ht : t ∈ Icc 0 T) : HasDerivAt w (W q (r t) (w t)) t := (e.solves _ ht).2
theorem basic : Small q u := (e.strip _ (left_mem_Icc.mpr e.duration.le)).basic

theorem h_d (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => ρ (r s)*w s) (-(ρ (r t)*w t)+q.h*v (r t)) t := by
  have hh : ρ (r t)*H q (r t) = q.h*v (r t) := by
    rw [H,show v (r t)^2 = v (r t)*v (r t) from sq _]
    have hm : m (r t)*(1+v (r t)) = 1 :=
      inv_mul_cancel₀ (add_pos one_pos (vp _)).ne'
    linear_combination q.h*v (r t)*(1+v (r t))*weight (r t)+q.h*v (r t)*hm
  convert! ((ρ_d _).comp t (e.dr ht)).mul (e.dw ht) using 1
  dsimp only [W,comp_apply]
  linear_combination -hh

theorem displacement {s : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc s T) :
    |r t-r s| ≤ (t-s)/1000 := by
  have hh : ∀ x ∈ Icc s t, |V q (r x) (w x)| ≤ 1/1000 := by
    intro x hx
    exact (e.strip _ ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩).radial.1.trans
      (by norm_num [tiny])
  rw [abs_le]
  have hr (x) (hx : x ∈ Icc s t) := e.dr (t := x) ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩
  have h₁ := Sky.rise ht.1 hr (m := -(1/1000)) (fun _ hx => neg_le_neg (abs_le.mp (hh _ hx)).2)
  have h₂ := Sky.rise ht.1 (fun x hx => (hr x hx).neg) (m := -(1/1000))
    (fun _ hx => by rw [neg_neg]; exact (abs_le.mp (hh _ hx)).1)
  simp only [Pi.neg_apply] at h₂
  constructor <;> linarith only [h₁,h₂]

end Flight

end DH5.Line.Lane
end
