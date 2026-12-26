module

public import Solution.TrialZero
public import Solution.ZeroFlat
public import Solution.ZeroBend

/-! ### Strict nonvanishing and the endpoint test at zero -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

namespace Guide.Trial
open Infinity Chart
variable {l : Filter ℕ} {p : ℕ → Params} {c : ℕ → ℝ} {C : ℕ → Orbit}
    {u : ℕ → Cuts} {z m f g : ℕ → ℝ → ℝ} {s : ℝ} (h : Trial l p c C u z m f g s)
include h

theorem stiffness_limit : Tendsto (fun i => stiff (p i) (c i) (Chart.left (C i)) (u i).s) l (𝓝 (-1)) := by
  have he := h.seq.norm.2.1.mono_left h.le
  have ht := ((h.small.pow 5).const_mul 5000000).add ((he.pow 2).const_mul 10000)
  norm_num at ht
  have hh : Tendsto (fun i => stiff (p i) (c i) (Chart.left (C i)) (u i).s + 1) l (𝓝 0) := by
    apply abs_bound_zero ht
    filter_upwards [h.sharp] with i hi
    exact (hi.left_stiff ⟨le_rfl,hi.joins.outlet.upper.trans (by norm_num)⟩).2
  simpa using hh.sub_const 1

theorem impossible [l.NeBot] : False := by
  let v := fun i => fL (p i) (C i) (u i)/kL (p i) (c i) (C i) (u i) *
    correction (p i) (c i) (C i) (u i) (f i) (g i) * weight (p i) (u i)
  have hv : Relative l (gap p c C u) v :=
    (h.left_rel.mul h.negligible h.distances).mul h.weight_rel h.distances
  have he := h.stiffness_limit.mul (hv.lim h.distances)
  unfold Relative at hv
  have hh := he.add hv
  rw [mul_one,add_zero] at hh
  obtain ⟨i,hi,hh⟩ := (h.sharp.and (hh.eventually_lt_const (by norm_num : (-1:ℝ)<0))).exists
  have hx := hi.product
  rw [lead,hi.pulse_eq,mul_assoc,mul_assoc,← mul_assoc (_ / kL _ _ _ _)] at hx
  change 1 < (1+stiff (p i) (c i) (Chart.left (C i)) (u i).s*gap p c C u i)*v i at hx
  have hd : 0 < gap p c C u i := hi.delta_pos
  change stiff (p i) (c i) (Chart.left (C i)) (u i).s*v i + (v i-1)/gap p c C u i < 0 at hh
  field_simp at hh
  linarith only [hx,hh]

end Guide.Trial

namespace Infinity.Bad
variable {p : ℕ → Params} {C : ℕ → Orbit} (h : Bad p C)
include h

theorem nonzero {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1))
    (hl : ∀ᶠ i in atTop, LSimple (p i) (c i)) : ∀ᶠ i in atTop, G (p i) (c i) ≠ 0 := by
  apply all_ultra
  intro l hle
  apply Ultrafilter.eventually_not.mpr
  intro he
  obtain ⟨_,_,_,_,_,_,ht⟩ := Guide.trials h hc hl hle he
  exact ht.impossible

theorem zeroTest : DH5.zeroTest p := by
  obtain ⟨c,hc,hl⟩ := h.toSequence.root_L
  refine ⟨c,hc,2*Real.exp (2/Bottom.a),by positivity,?_⟩
  filter_upwards [hl,h.nonzero hc hl,h.flat hc hl] with i hi hn hf
  exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2.ne',abs_pos.mpr hn,hf⟩

end Infinity.Bad

end DH5
end
