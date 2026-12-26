module

public import FourCycles.CompactFlow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Crossings of the positive ray

A stereographic angular coordinate is bounded away from the cut by π/2
in absolute value. Its speed has a positive lower bound on a compact annulus
with nonvanishing angular velocity.
-/

namespace FourCycles.Rotation
open Set Filter
open scoped Topology
noncomputable section

def ray : Set Plane := {z | 0 < z.1 ∧ z.2 = 0}
def closedRay : Set Plane := {z | 0 ≤ z.1 ∧ z.2 = 0}

theorem isClosed_closedRay : IsClosed closedRay :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq continuous_snd continuous_const)

theorem mem_ray {z : Plane} (h : z ∈ closedRay) (hn : z ≠ 0) : z ∈ ray :=
  ⟨h.1.lt_of_ne (by intro he; exact hn (Prod.ext he.symm h.2)), h.2⟩

def square (z : Plane) : ℝ := z.1^2 + z.2^2

theorem square_pos {z : Plane} (hz : z ≠ 0) : 0 < square z := by
  unfold square
  by_cases h : z.1 = 0
  · have hw : z.2 ≠ 0 := fun e => hz (Prod.ext h e)
    positivity
  · positivity

def angle (z : Plane) : ℝ := Real.arctan (z.2 / (Real.sqrt (square z) - z.1))

def speed (F : Field) (z : Plane) : ℝ := -wedge z (F.eval z) / (2 * square z)

private theorem stereographic {x y a dx dy : ℝ} (ha : 0 < a) (hh : a^2=x^2+y^2)
    (hx : a-x ≠ 0) :
    -(x*dy-y*dx) / (2*(x^2+y^2)) =
      1/(1+(y/(a-x))^2) *
      ((dy*(a-x)-y*((2*x*dx + 2*y*dy) / (2*a)-dx))/(a-x)^2) := by
  rw [← hh]
  have hg : (a-x)^2 + y^2 = 2*a*(a-x) := by nlinarith only [hh]
  field_simp
  rw [hg]
  linear_combination -2 * a * dy * hh

theorem angle_derivative {F : Field} {z : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt z (F.eval (z t)) t) (hn : z t ≠ 0) (hr : z t ∉ ray) :
    HasDerivAt (fun s => angle (z s)) (speed F (z t)) t := by
  have hp := square_pos hn
  have ha := Real.sqrt_pos.mpr hp
  have hh := Real.sq_sqrt hp.le
  have hx : Real.sqrt (square (z t)) - (z t).1 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at ha hh
    apply hr
    refine ⟨ha,?_⟩
    unfold square at hh
    nlinarith only [hh]
  have du : HasDerivAt (fun s => (z s).1) (F.eval (z t)).1 t := hd.fst
  have dw : HasDerivAt (fun s => (z s).2) (F.eval (z t)).2 t := hd.snd
  have hs := (((du.pow 2).fun_add (dw.pow 2)).sqrt hp.ne').fun_sub du
  convert! (dw.fun_div hs hx).arctan using 1
  simp only [speed, wedge, square, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact stereographic ha hh hx

def Turns (F : Field) (K : Set Plane) : Prop := ∀ z ∈ K, wedge z (F.eval z) ≠ 0

theorem Turns.ne {F : Field} {K : Set Plane} (h : Turns F K) {z : Plane}
    (hz : z ∈ K) : z ≠ 0 := by
  intro he
  apply h z hz
  simp [he, wedge]

theorem Turns.transverse {F : Field} {K : Set Plane} (h : Turns F K) {z : Plane}
    (hz : z ∈ K) (hr : z ∈ ray) : (F.eval z).2 ≠ 0 := by
  intro he
  exact h z hz (by simp [wedge,he,hr.2])

theorem Turns.speed_bound {F : Field} {K : Set Plane}
    (h : Turns F K) (hK : IsCompact K) (hn : K.Nonempty) :
    ∃ c > (0:ℝ), ∀ z ∈ K, c ≤ |speed F z| := by
  have hc : ContinuousOn (fun z => |speed F z|) K := by
    have hf : Continuous F.eval := F.smooth.continuous
    have hw : Continuous (fun z : Plane => -wedge z (F.eval z)) := by
      exact ((continuous_fst.mul hf.snd).sub (continuous_snd.mul hf.fst)).neg
    have hd : Continuous (fun z : Plane => 2 * square z) := by unfold square; fun_prop
    exact (hw.continuousOn.div hd.continuousOn
      (fun z hz => (mul_pos (by norm_num) (square_pos (h.ne hz))).ne')).abs
  obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hn hc
  exact ⟨|speed F x|,abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr (h x hx))
    (mul_pos (by norm_num) (square_pos (h.ne hx))).ne'),hm⟩

theorem angle_diff_lt (x y : Plane) : |angle x - angle y| < Real.pi := by
  have hx : angle x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := Real.arctan_mem_Ioo _
  have hy : angle y ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := Real.arctan_mem_Ioo _
  rw [abs_lt]
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

theorem Turns.crosses {F : Field} {K : Set Plane} (h : Turns F K)
    {c : ℝ} (hc : 0 < c) (hb : ∀ z ∈ K, c ≤ |speed F z|)
    {z : ℝ → Plane} (hd : F.ArcODE z 0 (1+Real.pi/c))
    (hz : ∀ t ∈ Icc 0 (1+Real.pi/c), z t ∈ K) :
    ∃ t ∈ Ioc 0 (1+Real.pi/c), z t ∈ ray := by
  by_contra! hne
  have hpi : 0 < Real.pi/c := div_pos Real.pi_pos hc
  have hder (t : ℝ) (ht : t ∈ Icc 1 (1+Real.pi/c)) :
      HasDerivAt (fun s => angle (z s)) (speed F (z t)) t := by
    have hp : 0 < t := zero_lt_one.trans_le ht.1
    exact angle_derivative (hd t ⟨hp.le,ht.2⟩) (h.ne (hz t ⟨hp.le,ht.2⟩)) (hne t ⟨hp,ht.2⟩)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s => angle (z s))
    (fun s => speed F (z s)) (show 1 < 1+Real.pi/c by linarith)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hh := hb (z t) (hz t ⟨(zero_lt_one.trans ht.1).le,ht.2.le⟩)
  rw [he,add_sub_cancel_left,abs_div,abs_of_pos hpi,le_div_iff₀ hpi,
    mul_div_cancel₀ _ hc.ne'] at hh
  exact (angle_diff_lt _ _).not_ge hh

theorem Turns.first_hit {F : Field} {K : Set Plane} (h : Turns F K)
    (hK : IsCompact K) (hi : F.Traps K) {x : Plane} (hx : x ∈ K) (hx' : x ∈ ray) :
    ∃ y ∈ K ∩ ray, F.FirstHit ray x y := by
  obtain ⟨c,hc,hcb⟩ := h.speed_bound hK ⟨x,hx⟩
  let T := 1+Real.pi/c
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨z,hz,hd⟩ := F.long_arc hK hi hx T
  have hk : ∀ t ∈ Icc 0 T, z t ∈ K := hi hd (hz.symm ▸ hx)
  obtain ⟨v,hv,hvr⟩ := h.crosses hc hcb hd hk
  have hder : HasDerivAt (fun t => (z t).2) (F.eval x).2 0 := by
    rw [← hz]; exact (hd 0 ⟨le_rfl,hT.le⟩).snd
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), (z t).2 ≠ 0 := hder.eventually_ne (h.transverse hx hx')
  obtain ⟨d,hd',hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  have hlow : ∀ t, 0 < t → z t ∈ ray → d ≤ t := by
    intro t ht hr
    by_contra! hh
    have hdist : dist t 0 < d := by simpa [Real.dist_eq,abs_of_pos ht] using hh
    exact hnear hdist ht.ne' hr.2
  have hcont : ContinuousOn z (Icc d T) :=
    fun t ht => (hd t ⟨hd'.le.trans ht.1,ht.2⟩).continuousAt.continuousWithinAt
  have hcp : IsCompact (Icc d T ∩ z ⁻¹' closedRay) :=
    isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedRay) inter_subset_left
  obtain ⟨u,⟨hu,hur⟩,hmin⟩ :=
    hcp.exists_isLeast ⟨v,⟨hlow v hv.1 hvr,hv.2⟩,hvr.1.le,hvr.2⟩
  have hu' := hd'.trans_le hu.1
  have hk' := hk u ⟨hu'.le,hu.2⟩
  refine ⟨z u,⟨hk',mem_ray hur (h.ne hk')⟩,u,hu',z,hz,rfl,
    fun t ht => hd t ⟨ht.1,ht.2.trans hu.2⟩,?_⟩
  intro t ht hh
  exact ht.2.not_ge (hmin ⟨⟨hlow t ht.1 hh,ht.2.le.trans hu.2⟩,hh.1.le,hh.2⟩)

theorem Turns.periodic_crosses {F : Field} {K : Set Plane} (h : Turns F K)
    (hk : IsCompact K) {Γ : Orbit} (hΓ : F.PeriodicOrbit Γ) (hsub : Γ ⊆ K) :
    (Γ ∩ ray).Nonempty := by
  obtain ⟨z,hz,_,_,rfl⟩ := hΓ
  obtain ⟨c,hc,hcb⟩ := h.speed_bound hk ⟨z 0,hsub (mem_range_self _)⟩
  obtain ⟨t,_,ht⟩ := h.crosses hc hcb (fun t _ => hz t) (fun t _ => hsub (mem_range_self t))
  exact ⟨z t,mem_range_self _,ht⟩
end
end FourCycles.Rotation
