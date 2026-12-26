module

public import Solution.Landing

/-! ### Comparison at a central exit with a nonlinear limiting graph -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane
abbrev GoodAlong (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) :=
  ∀ᶠ i in l, Good (p i) (c i) (Γ i)
abbrev High (p : ℕ → Params) (Γ : ℕ → Orbit) :=
  ∀ i, 1 ≤ floquetMultiplier (normalField (p i)) (Γ i)
abbrev inward (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (M : ℝ) :=
  loc p c Γ (-1) M
abbrev gainLog (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (K : ℝ) (i : ℕ) :=
  Real.log (Core.derivative (p i) (c i) (Γ i) (-K) K)

structure Vertical (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (b a H : ℝ) (z k : ℝ → ℝ) (K M B : ℝ) (d : ℕ → Shot) (g : ℕ → ℝ → ℝ) : Prop
    extends Core.Series l p c Γ b a H z k where
  high : High p Γ
  trip : Trip l p c Γ (-1) K M⁻¹ (sloped p c (-1) M) (inward p c Γ M) d g
  source : 0 < a-b*(-K)+z (-K)
  dest : 0 < a-b*K+z K
  over : a/b < K
  scale : 1000000 ≤ M
  large : 1 ≤ B
  cross : ∀ᶠ i in l, ∃ f, let x := Core.graph (p i) (c i) (Γ i) K
    Roof (p i) (c i) (Γ i) M (Core.point (p i) (c i) K) x f ∧
    deriv f x < 0 ∧ -deriv f x ≤ B ∧ |bend f x| ≤ B

namespace Vertical
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}
variable {B : ℝ} (e : Vertical l p c Γ b a H z k K M B d g)
include e

theorem kp : 0 < K := e.trip.long.scale
theorem span : -K < K := (neg_neg_of_pos e.kp).trans e.kp

theorem comparison :
    ∀ᶠ i in l, let y := inward p c Γ M i
      (-Real.log B ≤ logD (g i) y + gainLog p c Γ K i) ∧
      (floquetMultiplier (normalField (p i)) (Γ i) = 1 →
        |bend (g i) y| * B+B <
          -(Core.curvature (p i) (c i) (Γ i) (-K) K/Core.derivative (p i) (c i) (Γ i) (-K) K) →
        positiveBend (normalField (p i)) (Γ i)) := by
  filter_upwards [e.cross,e.extent (-K) K,e.trip.slide] with i hi hj hk
  obtain ⟨f,hf,hh,ha,hb⟩ := hi
  exact vertical_compare hk hj (e.high i) hf hh ha hb

theorem ratio :
    ∀ᶠ i in l, (d i).T/2 ≤ gainLog p c Γ K i := by
  filter_upwards [e.comparison,e.trip.coarse e.toSeries (by simpa using e.source),
    e.trip.long.time.eventually (eventually_ge_atTop (4*Real.log B)),e.trip.passage]
      with i hi hj ht hk
  change 4*Real.log B ≤ (d i).T at ht
  change -Real.log B ≤ logD (g i) (inward p c Γ M i) + gainLog p c Γ K i ∧ _ at hi
  linarith only [hi.1,(abs_le.mp hj).2,ht,hk.arc.duration]

theorem large_gain : Tendsto (gainLog p c Γ K) l atTop :=
  tendsto_atTop_mono' _ e.ratio (e.trip.long.time.atTop_div_const (by norm_num : (0:ℝ)<2))

theorem saddle : Core.Saddle b a H := by
  by_contra h
  obtain ⟨L,_,hv⟩ := e.toSeries.upper h e.span e.dest
  obtain ⟨i,hi,hj,hk⟩ := (hv.and ((e.extent (-K) K).and
    (e.large_gain.eventually (eventually_gt_atTop (Real.log L))))).exists
  exact hk.not_ge (Real.log_le_log (Core.effect e.span hj).pos hi)

theorem defect : ∀ᶠ i in l, h (p i) (c i) < 0 := by
  obtain ⟨r,hr,C,hc⟩ := e.loss e.span e.source e.dest
  have hp : 0 < (1-r)/2 := half_pos (sub_pos.mpr hr.2)
  let L := z K+1
  have hm : 4 ≤ M := by linarith only [e.scale]
  have ht := e.trip.long.time.const_mul_atTop hp
  filter_upwards [hc,e.comparison,e.trip.sharp e.toSeries e.source e.saddle hp,
    e.core K,e.core (-K),e.trip.slide,(e.lz K).eventually_lt_const (lt_add_one _),
    ht.eventually (eventually_gt_atTop (Real.log B+C+r*Real.log L)),
    ((e.seq.enormous hm).mono_left e.le).eventually (eventually_gt_atTop 0)]
      with i hi hj hk hu hv hs hy ht' hw
  by_contra! hh
  have h₁ := landing_height hs hv hh (by linarith only [hm]) hw
  have h₂ : Real.log (Core.curve p c Γ i K) ≤ Real.log L := Real.log_le_log hu.pos hy.le
  have h₃ : -Real.log B ≤ logD (g i) (inward p c Γ M i) +
      Real.log (deriv (Core.out (p i) (c i) (-K) K) (Core.curve p c Γ i (-K))) := hj.1
  change - (d i).T ≤ Real.log (Core.curve p c Γ i (-K)) at h₁
  change Real.log B+C+r*Real.log L < (1-r)/2*(d i).T at ht'
  linarith only [h₃,hi hh,ht',(abs_le.mp hk).2,mul_le_mul_of_nonneg_left h₁ hr.1,
    mul_le_mul_of_nonneg_left h₂ hr.1]

end Vertical

end DH5.Line
end
