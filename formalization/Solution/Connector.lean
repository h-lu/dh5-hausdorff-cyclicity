module

public import Solution.Return

/-! ### A smooth trajectory from a curved section to a straight section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {C : Orbit} {p n q : Point} {A : ℝ → Point} {x d : ℝ}

theorem line_zero (p n : Point) : line p n 0 = p := by simp [line]

theorem line_deriv (p n : Point) (s : ℝ) : HasDerivAt (line p n) n s := by
  simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const n).const_add p

theorem travel_in (hC : IsPeriodicOrbit X C) (hp : p ∈ C) (hq : q ∈ C) :
    ∃ d, Travel X p q d := by
  obtain ⟨γ,T,h₀,hm⟩ := exists_isMinimalPeriodParam hC p hp
  rw [hm.2.2.2.1] at hq
  obtain ⟨s,hs⟩ := hq
  obtain ⟨t,ht,he⟩ := (show Periodic γ T from hm.2.2.1).exists_mem_Ioc hm.1 s 0
  exact ⟨t,ht.1,γ,fun r _ => hm.2.1 r,h₀,he.symm.trans hs⟩

theorem flight {X : QuadField} (h : Travel X (A x) p d)
    (hc : ContDiffAt ℝ 2 A x) (hn : det2 (X.eval p) n ≠ 0) :
    ∃ f τ, C2 f x ∧ f x = 0 ∧ C2 τ x ∧ τ x = d ∧
      ∀ᶠ s in 𝓝 x, Travel X (A s) (line p n (f s)) (τ s) := by
  obtain ⟨hd,γ,hγ,h₀,h₁⟩ := h
  obtain ⟨a,b,ha,hb,_,Φ,_,hΦ⟩ := hγ.flow hd h₀
  obtain ⟨U,ho,hu,V,hv,hw,hs,hz,he⟩ :=
    quadFlow_contDiffOn_open ha (hd.trans hb) Φ (a' := a/2) (b' := (b+d)/2)
      (by linarith) (by linarith) (by linarith) (by linarith)
  let y := fun z : Point => Φ.flow (X,A z.1) z.2
  have hy : y (x,d) = p := (hΦ d (right_mem_Icc.mpr hd.le)).trans h₁
  have hc' : ContDiffAt ℝ 2 y (x,d) := by
    have ht : d ∈ Ioo (a/2) ((b+d)/2) := ⟨by linarith,by linarith⟩
    have hh := hs.contDiffAt ((isOpen_Ioo.prod (ho.prod hv)).mem_nhds (x := (d,X,A x)) ⟨ht,hu,hw⟩)
    have hj : ContDiffAt ℝ 2 (fun z : Point => (z.2,X,A z.1)) (x,d) :=
      contDiffAt_snd.prodMk (contDiffAt_const.prodMk (hc.comp _ contDiffAt_fst))
    exact (hh.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).comp (x,d) hj
  let H := fun z : Point => det2 (y z-p) n
  have hH : ContDiffAt ℝ 2 H (x,d) := by unfold H det2; fun_prop
  have hD : HasDerivAt (fun s => H (x,s)) (det2 (X.eval p) n) d := by
    have hh : HasDerivAt (fun s => y (x,s)) (X.eval (y (x,d))) d :=
      he (X,A x) ⟨hu,hw⟩ d ⟨ha.trans hd,hb⟩
    rw [hy] at hh
    exact hasDerivAt_det2_sub hh
  obtain ⟨τ,hτ,ht,ht',_⟩ := implicit_scalar hH (by norm_num) (by simp [H,hy,det2]) hD hn
  let w := fun s => y (s,τ s)
  let f := fun s => (n.1*((w s).1-p.1)+n.2*((w s).2-p.2))/(n.1^2+n.2^2)
  have hw' : ContDiffAt ℝ 2 w x := by
    exact (show ContDiffAt ℝ 2 y (x,τ x) by rw [hτ]; exact hc').comp x (contDiffAt_id.prodMk ht)
  refine ⟨f,τ,by unfold C2 f; fun_prop,by simp [f,w,hτ,hy],?_⟩
  refine ⟨ht,hτ,?_⟩
  have hm : τ x ∈ Ioo 0 b := hτ.symm ▸ (show d ∈ Ioo 0 b from ⟨hd,hb⟩)
  filter_upwards [ht',ht.continuousAt (isOpen_Ioo.mem_nhds hm),hc.continuousAt (hv.mem_nhds hw)]
    with s hi hj hk
  have hy' : w s = line p n (f s) :=
    eq_add_smul_of_det2_sub_eq_zero (fun h => hn (by simp [h,det2])) hi
  exact ⟨hj.1,Φ.flow (X,A s),
    fun t hh => he (X,A s) ⟨hu,hk⟩ t ⟨ha.trans_le hh.1,hh.2.trans_lt hj.2⟩,
    hz (X,A s) ⟨hu,hk⟩,hy'⟩

theorem connector (h : Travel X (A x) p d) (hc : ContDiffAt ℝ 2 A x)
    (hn : det2 (X.eval p) n ≠ 0) :
    ∃ f, Route X A (line p n) x f ∧ f x = 0 ∧
      ∃ k > 0, deriv f x * det2 (X.eval p) n = k * det2 (X.eval (A x)) (deriv A x) := by
  obtain ⟨f,τ,hf,he,ht,_,hv⟩ := flight h hc hn
  have hr : Route X A (line p n) x f := by
    refine ⟨hf,τ x + 1,?_⟩
    exact (hv.and (ht.continuousAt.tendsto.eventually_lt_const (lt_add_one _))).mono
      fun s hs => ⟨_,hs.2.le,hs.1⟩
  obtain ⟨hd,γ,hγ,h₀,h₁⟩ := hv.self_of_nhds
  let y := line p n ∘ f
  have hy : HasDerivAt y (deriv f x • n) x := (line_deriv p n _).scomp x hf.d
  have hh := hγ.det hd h₀ h₁ (hc.differentiableAt (by norm_num)).hasDerivAt hy ht.d
    (hv.mono fun _ hs => hs.2)
  rw [show y x = p by simp [y,he,line_zero]] at hh
  refine ⟨f,hr,he,Real.exp (∫ t in (0:ℝ)..τ x, X.div (γ t)),Real.exp_pos _,?_⟩
  rw [← hh]
  dsimp [det2]
  ring

end DH5
end
