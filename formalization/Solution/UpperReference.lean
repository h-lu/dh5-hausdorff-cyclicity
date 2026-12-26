module

public import Solution.Displacement

/-! ### Uniform coefficients for the normal displacement through the upper chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Infinity Track
open Upper (Pack pack unpack height error)

def width (C : Orbit) (u : Cuts) := 4*Real.sqrt (error C u.b)
def limitPoint (p : Params) (c : ℝ) := high p c 0
def e (p : Params) (c : ℝ) (u : Cuts) := u.top.pos-limitPoint p c

structure Coeff (p : Params) (c x y w r : ℝ) : Prop where
  small : |R p c x w| ≤ 1/32 ∧ |R p c y 0| ≤ 1/32 ∧ |Y p c y 0| ≤ 32
  errors : |R p c x w - R p c y 0| ≤ r ∧ |Y p c x w - Y p c y 0| ≤ r

theorem width_lim {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts} (h : Series p C u) :
    Tendsto (fun i => width (C i) (u i)) atTop (𝓝 0) := by
  have hh := (Upper.err_limit h.data.bad.toSequence h.data.right.limit).sqrt.const_mul 4
  rw [Real.sqrt_zero,mul_zero] at hh
  exact hh

theorem coeff_lim {ι : Type*} {l : Filter ι} {p : ι → Params} {c x y w b r : ι → ℝ} {z : ℝ}
    (hp : Tendsto (pack ∘ p) l (𝓝 0)) (hc : Tendsto c l (𝓝 1)) (hx : Tendsto x l (𝓝 z))
    (hz : |z| ≤ 2) (hb : Tendsto b l (𝓝 0))
    (hr : ∀ᶠ i in l, 0 ≤ b i ∧ 0 ≤ r i ∧ r i ≤ 1 ∧
      |y i-x i| ≤ b i^2*r i ∧ |w i| ≤ b i^2*r i) :
    ∀ᶠ i in l, Coeff (p i) (c i) (x i) (y i) (w i) (b i*r i) := by
  let U := fun i => (pack (p i),c i,x i,w i)
  let V := fun i => (pack (p i),c i,y i,(0:ℝ))
  let A := fun u : Pack × ℝ × ℝ × ℝ => R (unpack u.1) u.2.1 u.2.2.1 u.2.2.2
  let B := fun u : Pack × ℝ × ℝ × ℝ => Y (unpack u.1) u.2.1 u.2.2.1 u.2.2.2
  let k : Pack × ℝ × ℝ × ℝ := (0,1,z,0)
  have hA : ContDiffAt ℝ 1 A k := by
    simp only [A,R,N,D_eq,E,Upper.f,unpack,k]; fun_prop (disch := norm_num)
  have hB : ContDiffAt ℝ 1 B k := by
    simp only [B,Y,Upper.f,unpack,k]; fun_prop (disch := norm_num)
  have hf := hb.pow 2
  norm_num at hf
  have hy : Tendsto y l (𝓝 z) := tendsto_sum_zero hx (abs_bound_zero hf (hr.mono fun _ hi =>
    hi.2.2.2.1.trans (mul_le_of_le_one_right (sq_nonneg _) hi.2.2.1)))
  have hw : Tendsto w l (𝓝 0) := abs_bound_zero hf (hr.mono fun _ hi =>
    hi.2.2.2.2.trans (mul_le_of_le_one_right (sq_nonneg _) hi.2.2.1))
  have hu : Tendsto U l (𝓝 k) := hp.prodMk_nhds (hc.prodMk_nhds (hx.prodMk_nhds hw))
  have hv : Tendsto V l (𝓝 k) := hp.prodMk_nhds (hc.prodMk_nhds (hy.prodMk_nhds tendsto_const_nhds))
  have hd : ∀ᶠ i in l, dist (U i) (V i) ≤ b i^2*r i := by
    filter_upwards [hr] with i hi
    simpa [U,V,Prod.dist_eq,Real.dist_eq,abs_sub_comm] using And.intro hi.2.2.2.1 hi.2.2.2.2
  have he := hr.mono fun _ hi => And.intro hi.1 hi.2.1
  have ha : |A k| < 1/32 := by norm_num [A,R,N,k,D_eq,E,Upper.f,unpack]
  have hj : |B k| < 32 := by
    norm_num [B,Y,k,Upper.f,unpack,abs_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
    rw [sq_abs] at hh
    linarith only [hh]
  filter_upwards [(hA.continuousAt.tendsto.comp hu).abs.eventually_lt_const ha,
    (hA.continuousAt.tendsto.comp hv).abs.eventually_lt_const ha,
    (hB.continuousAt.tendsto.comp hv).abs.eventually_lt_const hj,
    small_difference hA hu hv hb he hd,small_difference hB hu hv hb he hd] with i h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨h₁.le,h₂.le,h₃.le⟩,h₄,h₅⟩

end DH5.Guide
end
