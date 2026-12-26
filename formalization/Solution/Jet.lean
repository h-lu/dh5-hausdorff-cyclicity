module

public import Solution.Canonical

/-! ### Two derivatives of a scalar map germ -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

abbrev C2 (f : ℝ → ℝ) (x : ℝ) := ContDiffAt ℝ 2 f x

def dd (f : ℝ → ℝ) := deriv (deriv f)

def bend (f : ℝ → ℝ) (x : ℝ) := dd f x / deriv f x

variable {f g : ℝ → ℝ} {x y : ℝ}

theorem two_eq (f : ℝ → ℝ) : iteratedDeriv 2 f = dd f := by
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]; rfl

theorem C2.d (h : C2 f x) : HasDerivAt f (deriv f x) x :=
  (h.differentiableAt (by norm_num)).hasDerivAt

theorem C2.dd (h : C2 f x) : HasDerivAt (deriv f) (DH5.dd f x) x :=
  ((h.derivWithin (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt one_ne_zero).hasDerivAt

theorem d_comp (hg : C2 g (f x)) (hf : C2 f x) :
    deriv (g ∘ f) x = deriv g (f x)*deriv f x := (hg.d.comp x hf.d).deriv

theorem dd_comp (hg : C2 g (f x)) (hf : C2 f x) :
    dd (g ∘ f) x = dd g (f x) * (deriv f x)^2 + deriv g (f x)*dd f x := by
  have he : deriv (g ∘ f) =ᶠ[𝓝 x] (deriv g ∘ f) * deriv f := by
    filter_upwards [hf.eventually (by simp),hf.continuousAt.eventually (hg.eventually (by simp))]
      with z hz hz'
    exact d_comp hz' hz
  rw [dd,he.deriv_eq,((hg.dd.comp x hf.d).mul hf.dd).deriv]
  dsimp only [comp_apply,DH5.dd]; ring

theorem bend_comp (hg : C2 g (f x)) (hf : C2 f x)
    (hn : deriv g (f x) ≠ 0) (hm : deriv f x ≠ 0) :
    bend (g ∘ f) x = bend g (f x)*deriv f x + bend f x := by
  rw [bend,dd_comp hg hf,d_comp hg hf,bend,bend]
  field_simp

theorem d_disp (hf : C2 f x) : deriv (disp f) x = deriv f x - 1 :=
  (hf.d.sub (hasDerivAt_id' x)).deriv

theorem dd_disp (hf : C2 f x) : iteratedDeriv 2 (disp f) x = dd f x := by
  rw [two_eq,dd]
  have he : deriv (disp f) =ᶠ[𝓝 x] fun t => deriv f t - 1 :=
    (hf.eventually (by simp)).mono fun _ hz => d_disp hz
  exact he.deriv_eq.trans (hf.dd.sub_const _).deriv

theorem implicit_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E × ℝ → ℝ} {p : E} {t v : ℝ} {n : WithTop ℕ∞}
    (hc : ContDiffAt ℝ n F (p,t)) (hn : 1 ≤ n) (he : F (p,t) = 0)
    (hd : HasDerivAt (fun s => F (p,s)) v t) (hv : v ≠ 0) :
    ∃ τ : E → ℝ, τ p = t ∧ ContDiffAt ℝ n τ p ∧
      (∀ᶠ u in 𝓝 p, F (u,τ u) = 0) ∧
      (∀ᶠ z in 𝓝 (p,t), F z = 0 ↔ τ z.1 = z.2) := by
  have hin : HasFDerivAt (fun s : ℝ => (p,s)) (ContinuousLinearMap.inr ℝ E ℝ) t :=
    ((hasFDerivAt_const p t).prodMk (hasFDerivAt_id t)).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have hn' := (lt_of_lt_of_le (by norm_num : (0 : WithTop ℕ∞) < 1) hn).ne'
  have hi : (fderiv ℝ F (p,t) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    exact (((hc.differentiableAt hn').hasFDerivAt.comp t hin).hasDerivAt.unique hd).trans_ne hv
  refine ⟨hc.implicitFunction hn' hi,hc.implicitFunction_apply_self hn' hi,
    hc.contDiffAt_implicitFunction hn' hi,?_,?_⟩
  · simpa only [he] using hc.eventually_apply_implicitFunction hn' hi
  simpa only [he] using hc.eventually_apply_eq_iff_implicitFunction hn' hi

structure Inverse (f g : ℝ → ℝ) (x : ℝ) : Prop where
  smooth : C2 f x
  ne : deriv f x ≠ 0
  rev : C2 g (f x)
  left : ∀ᶠ t in 𝓝 x, g (f t) = t
  right : ∀ᶠ t in 𝓝 (f x), f (g t) = t

theorem C2.inverse (hf : C2 f x) (hn : deriv f x ≠ 0) : ∃ g, Inverse f g x := by
  let H := fun z : Point => f z.2 - z.1
  have hc : ContDiffAt ℝ 2 H (f x,x) := (hf.comp (f x,x) contDiffAt_snd).sub contDiffAt_fst
  obtain ⟨g,_,hg,he,hu⟩ := implicit_scalar hc (by norm_num) (sub_self _)
    (hf.d.sub_const _) hn
  refine ⟨g,hf,hn,hg,?_,he.mono (fun _ h => sub_eq_zero.mp h)⟩
  have ht : Tendsto (fun z => (f z,z)) (𝓝 x) (𝓝 (f x,x)) :=
    hf.continuousAt.tendsto.prodMk_nhds tendsto_id
  exact (ht.eventually hu).mono fun _ h => h.mp (sub_self _)

theorem Inverse.inv (h : Inverse f g x) : g (f x) = x := h.left.self_of_nhds

theorem Inverse.first (h : Inverse f g x) : deriv g (f x) = (deriv f x)⁻¹ := by
  have he := (h.rev.d.comp x h.smooth.d).congr_of_eventuallyEq (f₁ := fun z => z)
    (show g ∘ f =ᶠ[𝓝 x] fun z => z from h.left).symm
  exact eq_inv_of_mul_eq_one_left (he.unique (hasDerivAt_id' x))

theorem Inverse.second (h : Inverse f g x) : bend g (f x) * deriv f x = -bend f x := by
  have hn : deriv g (f x) ≠ 0 := h.first.trans_ne (inv_ne_zero h.ne)
  have he : g ∘ f =ᶠ[𝓝 x] id := h.left
  have hz : bend (g ∘ f) x = 0 := by
    rw [bend,dd,he.deriv.deriv_eq]
    simp
  rw [bend_comp h.rev h.smooth hn h.ne] at hz
  exact eq_neg_of_add_eq_zero_left hz

end DH5
end
