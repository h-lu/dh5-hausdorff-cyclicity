module

public import Solution.MovingEffect

/-! ### Scalar transitions to a smooth graph with arbitrary slope -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Scalar

def addHeight (a : ℝ) : ℝ → ℝ := fun s => s+a

theorem add_d (a t : ℝ) : HasDerivAt (addHeight a) 1 t := (hasDerivAt_id' _).add_const _
theorem add_bend (a t : ℝ) : bend (addHeight a) t = 0 := by
  have hh : deriv (addHeight a) = fun _ => 1 := funext fun x => (add_d a x).deriv
  simp [bend,dd,hh]

variable {U : Set Point} {X : QuadField} {F G H σ : Eqn} {a b w : ℝ}
    {Z : ChartMap} {u J J₁ : ℝ → ℝ}

theorem slanted (hf : Frame X F σ Z U)
    (ho : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry F) U)
    (hu : Trace U F (min a b) (max a b) u)
    (hp : ∀ t ∈ uIcc a b, 0 < (b-a)*σ t (u t))
    (hg : ∀ t ∈ uIcc a b, ∀ᶠ z in 𝓝 (u t), HasDerivAt (F t) (G t z) z)
    (hh : ∀ t ∈ uIcc a b, HasDerivAt (G t) (H t (u t)) (u t))
    (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (hJ₁ : ContDiff ℝ (⊤ : ℕ∞) J₁)
    (hj : ∀ t, HasDerivAt J (J₁ t) t) (hb : u b = J b)
    (hd : HasDerivAt (fun t => F t (J t)-J₁ t) w b) (hle : F b (J b)-J₁ b ≠ 0) :
    ∃ τ, Hit X Z a b u J (fun t => G t (u t)) (fun t => H t (u t))
      (F b (J b)-J₁ b) (G b (J b)-w/(F b (J b)-J₁ b)) τ := by
  let f : Eqn := fun t z => F t (z+J t)-J₁ t
  let z := fun t => u t-J t
  let m := fun p : Point => (p.1,p.2+J p.1)
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := contDiff_fst.prodMk (contDiff_snd.add (hJ.comp contDiff_fst))
  have h₀ : Frame X f (fun t s => σ t (s+J t)) (fun t s => Z t (s+J t)) (m ⁻¹' U) := by
    refine ⟨hf.opened.preimage hm.continuous,
      hf.rate.comp hm.continuous.continuousOn (fun _ h => h),?_⟩
    intro v t ht hx
    apply hf.equation (u := fun r => v r+J r) ht
    simpa only [f,sub_add_cancel] using! hx.add (hj t)
  have h₁ : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry f) (m ⁻¹' U) :=
    (ho.comp hm.contDiffOn (fun _ h => h)).sub (hJ₁.comp contDiff_fst).contDiffOn
  have h₂ : Trace (m ⁻¹' U) f (min a b) (max a b) z := by
    intro t ht
    simpa only [mem_preimage,m,f,z,sub_add_cancel] using!
      And.intro (hu _ ht).1 ((hu _ ht).2.sub (hj t))
  have h₃ (t) (ht : t ∈ uIcc a b) : 0 < (b-a)*σ t (z t+J t) := by
    simpa only [z,sub_add_cancel] using hp t ht
  have h₄ (t) (ht : t ∈ uIcc a b) :
      ∀ᶠ s in 𝓝 (z t), HasDerivAt (f t) (G t (s+J t)) s := by
    have hv : Tendsto (addHeight (J t)) (𝓝 (z t)) (𝓝 (u t)) := by
      simpa only [addHeight,z,sub_add_cancel] using (add_d (J t) (z t)).continuousAt.tendsto
    filter_upwards [hv.eventually (hg t ht)] with s hs
    simpa only [mul_one] using! ((hs.comp s (add_d (J t) s)).sub_const (J₁ t))
  have h₅ (t) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun v => G t (v+J t)) (H t (z t+J t)) (z t) := by
    have hv : HasDerivAt (G t) (H t (z t+J t)) (addHeight (J t) (z t)) := by
      simpa only [addHeight,z,sub_add_cancel] using hh t ht
    simpa only [mul_one] using! hv.comp _ (add_d _ _)
  have hz : z b = 0 := sub_eq_zero.mpr hb
  have h₆ : HasDerivAt (fun t => f t (z b)) w b := by
    simpa only [f,hz,zero_add] using hd
  obtain ⟨τ,hh'⟩ := moving_effect (H := fun t s => H t (s+J t)) h₀ h₁ h₂ h₃ h₄ h₅ h₆
    (by simpa only [f,hz,zero_add] using hle)
  simp only [f,hz,zero_add,show ∀ t, z t+J t = u t from fun _ => sub_add_cancel _ _] at hh'
  let α := addHeight (-J a)
  have he : α (u a) = z a := by simp [α,z,addHeight,sub_eq_add_neg]
  have hc : C2 α (u a) := by unfold C2 α addHeight; fun_prop
  have hr := hh'.route.1
  rw [← he] at hr
  have hn : deriv τ (α (u a)) ≠ 0 := by
    rw [he]
    exact left_ne_zero_of_mul (hh'.first.trans_ne (neg_ne_zero.mpr (Real.exp_pos _).ne'))
  have ha : deriv α (u a) = 1 := (add_d _ _).deriv
  refine ⟨τ ∘ α,hh'.route.reparam hc he (hr.comp _ hc) ?_ (Eventually.of_forall (fun _ => by simp)),
    by rw [comp_apply,he,hh'.endpoint],?_,?_⟩
  · filter_upwards with t
    simp [α,addHeight]
  · rw [d_comp hr hc,ha,mul_one,he,hh'.first]
  rw [bend_comp hr hc hn (by rw [ha]; norm_num),show bend α (u a) = 0 from add_bend _ _,
    d_comp hr hc,ha,mul_one,mul_one,add_zero,he,hh'.second]

end DH5.Scalar
end
