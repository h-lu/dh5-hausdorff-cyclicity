module

public import Solution.RegularCompare

/-! ### Two side transfers related by a regular central passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

abbrev scale (p : ℕ → Params) (c : ℕ → ℝ) (i : ℕ) := unit (p i) (c i)
abbrev dist (p : ℕ → Params) (c : ℕ → ℝ) (d : ℕ → Shot) (i : ℕ) :=
  length (scale p c i) (d i).r
abbrev multiplier (p : ℕ → Params) (Γ : ℕ → Orbit) (i : ℕ) :=
  floquetMultiplier (normalField (p i)) (Γ i)
abbrev vel (u : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) := deriv (u i) (x i)
abbrev curv (u : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) := bend (u i) (x i)
abbrev lg (u : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) := logD (u i) (x i)
abbrev left (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (M : ℝ) :=
  inward p c Γ M

structure Pair (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (z k : ℝ → ℝ) (K M B : ℝ) (j : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (d t : ℕ → Shot)
    (f g u : ℕ → ℝ → ℝ) : Prop extends Core.Series l p c Γ 0 1 0 z k where
  high : High p Γ
  wrong : ∀ᶠ i in l, ¬ Good (p i) (c i) (Γ i)
  large : 1000000 ≤ M
  bound : 1 ≤ B
  L : Trip l p c Γ (-1) K M⁻¹ (sloped p c (-1) M) (left p c Γ M) d f
  R : Trip l p c Γ 1 K M⁻¹ j x t g
  top : ∀ᶠ i in l, Roof (p i) (c i) (Γ i) M (gate (p i) (c i) 1 (j i)) (x i) (u i)
  jets : ∀ᶠ i in l, 0 < vel u x i ∧ vel u x i ≤ 2 ∧
    -(3*dist p c d i+B) ≤ Real.log (vel u x i) ∧ |curv u x i| ≤ B
  gap : Tendsto (fun i => left p c Γ M i-x i) l atTop

namespace Pair
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}
variable (e : Pair l p c Γ z k K M B j x d t f g u)
include e

theorem kp : 0 < K := e.L.long.scale
theorem wp : 0 < M⁻¹ := e.L.toGate.pos
theorem span : -K < K := (neg_neg_of_pos e.kp).trans e.kp

theorem unit_j : ∀ᶠ i in l, Line.j (p i) (c i) = scale p c i^2 := by
  have h₀ := e.lb.abs
  have h₁ := e.lH.abs
  rw [abs_zero] at h₀ h₁
  filter_upwards [e.seq.scales.filter_mono e.le,h₀.eventually_lt_const one_pos,
    h₁.eventually_lt_const one_pos,e.la.eventually_const_lt one_pos] with i hi ha hb hc
  have hp := hi.pos
  simp only [Core.cfg,Core.data,abs_div,abs_neg,abs_pow,abs_of_pos hp] at ha hb hc
  rcases hi.full with h|h|h
  · exact (((div_lt_one hp).mp ha).ne h).elim
  · rwa [abs_of_pos ((div_pos_iff_of_pos_right (pow_pos hp 2)).mp hc)] at h
  exact (((div_lt_one (pow_pos hp 3)).mp hb).ne h).elim

theorem bridge :
    ∃ C > 0, ∀ᶠ i in l, Core.Bridge (p i) (c i) (Γ i) (-K) K C :=
  e.toSeries.bridge ⟨rfl,rfl,rfl⟩ e.span

theorem times : ∀ᶠ i in l,
    |lg f (left p c Γ M) i+(d i).T| ≤ (d i).T/100 ∧
    |lg g x i+(t i).T| ≤ (t i).T/100 :=
  (e.L.coarse e.toSeries (by linarith only [e.nonneg (-1*K)])).and
    (e.R.coarse e.toSeries (by linarith only [e.nonneg (1*K)]))

theorem comparison : ∀ᶠ i in l,
    lg g x i ≤ lg f (left p c Γ M) i+gainLog p c Γ K i+Real.log (vel u x i) ∧
    (multiplier p Γ i = 1 →
      lg g x i = lg f (left p c Γ M) i+gainLog p c Γ K i+Real.log (vel u x i) ∧
      (curv g x i < Core.curvature (p i) (c i) (Γ i) (-K) K*
        (vel f (left p c Γ M) i*vel u x i)+curv f (left p c Γ M) i*vel u x i+curv u x i →
        positiveBend (normalField (p i)) (Γ i))) := by
  obtain ⟨_,_,he⟩ := e.bridge
  filter_upwards [e.L.slide,e.R.slide,e.top,e.jets,he] with i hi hj hk hv hb
  exact regular_compare hi hj hk hv.1 hb (e.high i)

theorem coarse : ∀ᶠ i in l, 95/100*(d i).T ≤ (t i).T ∧
    (multiplier p Γ i = 1 → 95/100*(t i).T ≤ (d i).T) := by
  obtain ⟨C,_,hC⟩ := e.bridge
  filter_upwards [hC,e.times,e.comparison,e.jets,e.R.passage,
    e.L.long.time.eventually (eventually_ge_atTop (1000*(C+B+1))),
    e.L.long.dominance.eventually_lt_const (by norm_num : (0:ℝ) < 1/1000)]
    with i hi hj hk hh hr ht hd
  change 1000*(C+B+1) ≤ (d i).T at ht
  change dist p c d i / (d i).T < 1/1000 at hd
  have h₀ : |gainLog p c Γ K i| ≤ C := hi.first
  have h₁ : Real.log (vel u x i) ≤ 1 := (Real.log_le_sub_one_of_pos hh.1).trans
    (by linarith only [hh.2.1])
  have h₂ := (div_lt_iff₀ (show 0 < (d i).T by linarith only [ht,e.bound,(abs_nonneg _).trans h₀])).mp hd
  constructor
  · linarith only [ht,e.bound,(abs_le.mp h₀).2,h₁,hk.1,(abs_le.mp hj.1).2,(abs_le.mp hj.2).1,
      hr.arc.duration]
  intro hn
  linarith only [ht,e.bound,h₂,hh.2.2.1,(abs_le.mp h₀).1,(hk.2 hn).1,(abs_le.mp hj.1).1,
    (abs_le.mp hj.2).2,hr.arc.duration]

end Pair

end DH5.Line.Regular
end
