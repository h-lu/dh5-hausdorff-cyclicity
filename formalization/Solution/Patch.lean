module

public import Solution.Partial

/-! ### Local rescaling to a fixed smooth family of scalar equations -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Law (E : Type*) := E × ℝ → ℝ → ℝ

structure Patch (L : Law E) (k : E) (w : ℝ) (F : Eqn) (B : ℝ → ℝ) (t x : ℝ) : Prop where
  base : ∀ r, B (x+r) = L (k,0) r
  actual : ∀ r, F t (x+r) = L (k,w) r
  time : ∀ s, F s x = L (k,w*Real.exp (t-s)) 0

def J (F : Eqn) (B : ℝ → ℝ) (t x b : ℝ) :=
  |F t x-B x| ≤ fast b t ∧
  |deriv (F t) x-deriv B x| ≤ fast b t ∧
  |dd (F t) x-dd B x| ≤ fast b t ∧
  |deriv (fun s => F s x) t| ≤ fast b t

variable {L : Law E} {k : E} {w t x : ℝ} {F : Eqn} {B : ℝ → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Patch.aux (h : Patch L k w F B t x) :
    F t x = L (k,w) 0 ∧ B x = L (k,0) 0 ∧
    deriv (F t) x = part L (k,w) 0 ∧ deriv B x = part L (k,0) 0 ∧
    dd (F t) x = part (part L) (k,w) 0 ∧ dd B x = part (part L) (k,0) 0 := by
  have hd := congrArg (fun f : ℝ → ℝ => deriv f 0) (funext h.actual)
  have hd' := congrArg (fun f : ℝ → ℝ => deriv f 0) (funext h.base)
  have he := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f 0) (funext h.actual)
  have he' := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f 0) (funext h.base)
  simp only [iteratedDeriv_comp_const_add,deriv_comp_const_add,add_zero,two_eq] at hd hd' he he'
  exact ⟨by simpa using h.actual 0,by simpa using h.base 0,hd,hd',he,he'⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Patch.clock (h : Patch L k w F B t x)
    (hc : DifferentiableAt ℝ (fun z => L (k,z) 0) w) :
    deriv (fun s => F s x) t = deriv (fun z => L (k,z) 0) w * (-w) := by
  have ht : HasDerivAt (fun s => w*Real.exp (t-s)) (-w) t := by
    simpa using! ((hasDerivAt_id' t).const_sub t).exp.const_mul w
  rw [funext h.time]
  exact (hc.hasDerivAt.comp_of_eq t ht (by simp)).deriv

variable {ι : Type*} {l : Filter ι} {k₀ : E} {p : ι → E} {a b r y : ι → ℝ}
  {f : ι → Eqn} {g : ι → ℝ → ℝ}

theorem small_height (hb : Tendsto b l (𝓝 0))
    (hh : ∀ᶠ i in l, 0 ≤ r i ∧ |a i| ≤ (b i)^2*Real.exp (-r i/2)) :
    Tendsto a l (𝓝 0) := by
  apply abs_bound_zero (by simpa using! hb.pow 2 : Tendsto (fun i => (b i)^2) l (𝓝 0))
  filter_upwards [hh] with i hi
  exact hi.2.trans (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
    (by linarith only [hi.1])))

theorem local_estimate (hl : ContDiffAt ℝ 4 (uncurry L) ((k₀,0),0))
    (hp : Tendsto p l (𝓝 k₀)) (hb : Tendsto b l (𝓝 0))
    (hh : ∀ᶠ i in l, 0 < b i ∧ 0 ≤ r i ∧ |a i| ≤ (b i)^2*Real.exp (-r i/2) ∧
      Patch L (p i) (a i) (f i) (g i) (r i) (y i)) :
    ∀ᶠ i in l, J (f i) (g i) (r i) (y i) (b i) := by
  have ha := small_height hb (hh.mono fun _ hi => ⟨hi.2.1,hi.2.2.1⟩)
  let u := fun i => ((p i,a i),(0:ℝ))
  let v := fun i => ((p i,(0:ℝ)),(0:ℝ))
  have ht := hp.prodMk_nhds ha
  have hu : Tendsto u l (𝓝 ((k₀,0),0)) := ht.prodMk_nhds tendsto_const_nhds
  have hv : Tendsto v l (𝓝 ((k₀,0),0)) :=
    (hp.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  have hh' : ∀ᶠ i in l, 0 ≤ b i ∧ 0 ≤ Real.exp (-r i/2) :=
    hh.mono fun _ hi => ⟨hi.1.le,(Real.exp_pos _).le⟩
  have hd : ∀ᶠ i in l, dist (u i) (v i) ≤ (b i)^2*Real.exp (-r i/2) := by
    filter_upwards [hh] with i hi
    simpa [u,v,Prod.dist_eq] using hi.2.2.1
  have h₁ := partial_smooth (n := 3) hl
  have h₂ := partial_smooth (n := 2) h₁
  let W := fun (k : E) (w : ℝ) => L (k,w) 0
  have hw : ContDiffAt ℝ 2 (uncurry W) (k₀,0) :=
    (hl.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4)).comp (k₀,(0:ℝ)) (g := uncurry L) (f := fun z : E × ℝ => (z,(0:ℝ)))
      (show ContDiffAt ℝ 2 (fun z : E × ℝ => (z,(0:ℝ))) _ by fun_prop)
  have hw' := (partial_smooth (n := 1) hw).continuousAt.tendsto.comp ht
  have hn := small_product hb hw' hh' (hh.mono fun i hi =>
    show |-a i| ≤ _ from (abs_neg _).trans_le hi.2.2.1)
  filter_upwards [hh,small_difference (hl.of_le (by norm_num)) hu hv hb hh' hd,
    small_difference (h₁.of_le (by norm_num)) hu hv hb hh' hd,
    small_difference (h₂.of_le (by norm_num)) hu hv hb hh' hd,
    ht.eventually (hw.eventually (by simp)),hn] with i hi h₀ hd₁ hd₂ hw₁ hw₂
  have h := hi.2.2.2
  obtain ⟨he,hf,hg,hh₁,hh₂,hj⟩ := h.aux
  rw [J,he,hf,hg,hh₁,hh₂,hj,h.clock ((on_slice hw₁).differentiableAt (by norm_num))]
  exact ⟨h₀,hd₁,hd₂,hw₂⟩

end DH5.Track
end
