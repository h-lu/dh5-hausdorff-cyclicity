module

public import Solution.LegModel

/-! ### The limiting shooting value and sign of its section derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {J : Cuts} {q : Param} {x j : ℝ}

theorem GoodLeg.model (h : L.GoodLeg J q j x) (hq : q.2.1 = 0) :
    L.leg J q j x = baseLeg J j x := by
  obtain ⟨u,hu⟩ := h.good
  rw [leg,baseLeg,hu.exit]
  congr 1
  let f := fun t => intercept (u t) t
  have hf (s) (hs : s ∈ uIcc x (-j*J.N)) : HasDerivAt f 0 s := by
    obtain ⟨hv,hd⟩ := hu.at_time (t := s) hs
    have hn : u s ≠ 0 := left_ne_zero_of_mul (show 0 < u s*L.cross q 1 s (u s) from hv).ne'
    rw [reg_zero hq hn] at hd
    convert! intercept_d hd (hasDerivAt_id' s) using 1
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hf intervalIntegrable_const
  rw [intervalIntegral.integral_const,smul_zero,eq_comm,sub_eq_zero] at hh
  have hx : u x = signed j J.Z := hu.1
  unfold f at hh
  rw [hx] at hh
  rw [Three.model,← hh,intercept,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  ring

theorem GoodLeg.near (h : L.GoodLeg J q j x) :
    ∀ᶠ p : Param × ℝ in 𝓝 (q,x), L.GoodLeg J p.1 j p.2 := by
  have hc : Continuous (fun p : Param × ℝ => j*(p.2+j*J.N)) := by fun_prop
  have ht : Continuous (fun p : Param × ℝ => (p.1,p.2,signed j J.Z)) := by fun_prop
  filter_upwards [(hc.tendsto (q,x)).eventually_const_lt h.slopes,
    (ht.tendsto (q,x)).eventually h.good.persistence.2] with p hp hs
  exact ⟨hp,hs⟩

theorem GoodLeg.smooth (h : L.GoodLeg J q j x) :
    ContDiffAt ℝ 1 (fun p : Param × ℝ => L.leg J p.1 j p.2) (q,x) := by
  unfold leg
  apply contDiffAt_const.mul
  exact (h.good.persistence.1.of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))).comp (q,x)
    (f := fun p : Param × ℝ => (p.1,p.2,signed j J.Z)) (by fun_prop)

theorem GoodLeg.base_d (h : L.GoodLeg J center j x) : HasDerivAt (L.leg J center j)
    (j/J.N*((signed j J.Z+x)*Real.exp x*Real.exp (j*J.N))) x := by
  apply (Law.base_d ..).congr_of_eventuallyEq
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.near] with y hy
  exact hy.model rfl

theorem base_left (hZ : Real.exp J.Z ≤ 1/8) (hN : 1 < J.N) (hx : x ∈ Icc (1/4:ℝ) (3/4)) :
    |baseLeg J (-1) x-1| ≤ 2/J.N := by
  have hn : 0 < J.N := one_pos.trans hN
  have he := Real.exp_le_one_iff.mpr (by linarith only [hx.2,hN] : x-J.N ≤ 0)
  have hh : -1 ≤ signed (-1) J.Z+x-1 := by unfold signed; linarith only [hZ,hx.1]
  have hh' : signed (-1) J.Z+x-1 ≤ 0 := by unfold signed; linarith only [Real.exp_pos J.Z,hx.2]
  rw [baseLeg,neg_neg,one_mul,model_eq,abs_le]
  have hv := mul_le_mul_of_nonpos_left he hh'
  have hp := mul_nonpos_of_nonpos_of_nonneg hh' (Real.exp_pos (x-J.N)).le
  constructor <;> field_simp <;> linarith only [hp,hv,hh]

end DH5.Three.Law
end
