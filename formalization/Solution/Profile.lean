module

public import Solution.Branch
public import Solution.LineLimit

/-! ### Pointwise and locally uniform limits of reciprocal radii -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

structure Profile {ι : Type*} (l : Filter ι) (p : ι → Params) (C : ι → Orbit)
    (q : ℝ) (u v : ℝ → ℝ) : Prop extends Coeff l p q 0 where
  reg : ∀ᶠ i in l, Regular (p i) (C i)
  small : Tendsto (fun i => slack (C i)) l (𝓝 0)
  right : ∀ t, Tendsto (fun i => U (C i) t) l (𝓝 (u t))
  left : ∀ t, Tendsto (fun i => V (C i) t) l (𝓝 (v t))

theorem select_profile {p : ℕ → Params} {C : ℕ → Orbit} {q : ℝ} (hs : Sequence p C q)
    (hq : q = 0 ∨ q = 1) {l : Ultrafilter ℕ} (hl : ↑l ≤ (atTop : Filter ℕ)) :
    ∃ u v, Profile l p C q u v := by
  obtain ⟨a,c,d,x,y,h⟩ := select_family hs.norm hs.orbit hs.coeff hl
  have ha := tendsto_nhds_unique h.a₀ ((hs.intercept hq).mono_left hl)
  subst a
  have hU (t : ℝ) : ∃ x, Tendsto (fun i => U (C i) t) l (𝓝 x) := by
    apply finite_limit (K := 12+2*|t|)
    exact h.reg.mono fun _ hi => hi.hit (hit_U hi.orbit.2 t)
  have hV (t : ℝ) : ∃ x, Tendsto (fun i => V (C i) t) l (𝓝 x) := by
    apply finite_limit (K := 12+2*|t|)
    exact h.reg.mono fun _ hi => by simpa only [abs_neg] using hi.hit (hit_V hi.orbit.2 t)
  choose u hu using hU
  choose v hv using hV
  exact ⟨u,v,h.toCoeff,h.reg,h.slack,hu,hv⟩

namespace Profile
variable {ι κ : Type*} {l : Filter ι} {p : ι → Params} {C : ι → Orbit} {q : ℝ}
  {u v : ℝ → ℝ} (h : Profile l p C q u v) {s : ι → ℝ} {t : ℝ}
include h

theorem comp {g : Filter κ} {j : κ → ι} (hj : Tendsto j g l) :
    Profile g (p ∘ j) (C ∘ j) q u v :=
  ⟨h.toCoeff.comp hj,hj.eventually h.reg,h.small.comp hj,fun _ => (h.right _).comp hj,
    fun _ => (h.left _).comp hj⟩

theorem lim_U (hs : Tendsto s l (𝓝 t)) : Tendsto (fun i => U (C i) (s i)) l (𝓝 (u t)) := by
  apply tendsto_sum_zero (h.right t)
  apply abs_bound_zero (f := fun i => 2*|s i-t|)
  · simpa using! (hs.sub_const t).abs.const_mul 2
  exact h.reg.mono fun _ hi => hi.lip _ _

theorem lim_V (hs : Tendsto s l (𝓝 t)) : Tendsto (fun i => V (C i) (s i)) l (𝓝 (v t)) := by
  apply tendsto_sum_zero (h.left t)
  apply abs_bound_zero (f := fun i => (1+slack (C i))*|s i-t|)
  · simpa using! (h.small.const_add 1).mul (hs.sub_const t).abs
  exact h.reg.mono fun _ hi => lip_V hi.orbit _ _

theorem lim_F (hs : Tendsto s l (𝓝 t)) (ht : u t+q*t ≠ 0) :
    Tendsto (fun i => F (p i) (s i) (U (C i) (s i))) l (𝓝 (-(u t*(u t+t))/(u t+q*t))) := by
  have hd := h.lim_den hs (h.lim_U hs)
  rw [zero_add] at hd
  exact ((h.lim_U hs).mul (h.lim_num hs (h.lim_U hs))).neg.div hd ht

theorem lim_rhs (hs : Tendsto s l (𝓝 t)) (ht : -v t+q*t ≠ 0) :
    Tendsto (fun i => Rhs (p i) (s i) (V (C i) (s i))) l
      (𝓝 (-(-(-v t*(-v t+t))/(-v t+q*t)))) := by
  have hd := h.lim_den hs (h.lim_V hs).neg
  rw [zero_add] at hd
  exact (((h.lim_V hs).neg.mul (h.lim_num hs (h.lim_V hs).neg)).neg.div hd ht).neg

variable [l.NeBot]

theorem nonneg (t : ℝ) : 0 ≤ u t ∧ 0 ≤ v t :=
  ⟨ge_of_tendsto (h.right t) (h.reg.mono fun _ hi => (pos_U hi.orbit.2 t).le),
    ge_of_tendsto (h.left t) (h.reg.mono fun _ hi => (pos_V hi.orbit.2 t).le)⟩

theorem angular (t : ℝ) : 0 ≤ u t+q*t ∧ -v t+q*t ≤ 0 := by
  have ha := ge_of_tendsto (h.lim_den tendsto_const_nhds (h.right t))
    (h.reg.mono fun _ hi => (den_U hi.orbit t).le)
  have hb := le_of_tendsto (h.lim_den tendsto_const_nhds (h.left t).neg)
    (h.reg.mono fun _ hi => (den_V hi.orbit t).le)
  simpa only [zero_add] using And.intro ha hb

theorem anti : Antitone u := by
  intro x y hxy
  have ht := (h.right y).add (h.small.mul_const (x-y))
  rw [zero_mul,add_zero] at ht
  refine le_of_tendsto_of_tendsto ht (h.right x) ?_
  filter_upwards [h.reg] with i hi
  exact (add_le_add le_rfl (mul_le_mul_of_nonpos_right (bound_U hi.orbit y).2
    (sub_nonpos.mpr hxy))).trans (upper hi.orbit y x)

theorem mono : Monotone v := by
  intro x y hxy
  have ht := (h.left x).add (h.small.neg.mul_const (y-x))
  rw [neg_zero,zero_mul,add_zero] at ht
  refine le_of_tendsto_of_tendsto ht (h.left y) ?_
  filter_upwards [h.reg] with i hi
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (bound_V hi.orbit x).1
    (sub_nonneg.mpr hxy))).trans (lower hi.orbit x y)

theorem lipschitz (x y : ℝ) : |u x-u y| ≤ |x-y| ∧ |v x-v y| ≤ |x-y| := by
  have ht := (h.small.const_add 1).mul_const |x-y|
  rw [add_zero,one_mul] at ht
  exact ⟨le_of_tendsto_of_tendsto ((h.right x).sub (h.right y)).abs ht
    (h.reg.mono fun _ hi => lip_U hi.orbit x y),
    le_of_tendsto_of_tendsto ((h.left x).sub (h.left y)).abs ht
    (h.reg.mono fun _ hi => lip_V hi.orbit x y)⟩

theorem continuous : Continuous u ∧ Continuous v := by
  have hc {f : ℝ → ℝ} (hf : ∀ x y, |f x-f y| ≤ |x-y|) : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro s
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro t ht
    simp only [Real.dist_eq] at *
    exact (hf t s).trans_lt ht
  exact ⟨hc (fun x y => (h.lipschitz x y).1),hc (fun x y => (h.lipschitz x y).2)⟩

end Profile
end DH5.Chart
end
