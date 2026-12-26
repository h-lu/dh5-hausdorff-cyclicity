module

public import Solution.RightSignal

/-! ### Convergence of both variational coefficients on regular portions of a graph -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Finite

open Chart
open Upper (Pack pack unpack)

variable {ι : Type*} {l : Filter ι} {p : ι → Params} {s u : ι → ℝ} {t : ℝ}

theorem scaled_G_limit (hp : Tendsto (pack ∘ p) l (𝓝 0)) (hs : Tendsto s l (𝓝 t))
    (hu : Tendsto (fun i => Bottom.size (p i)/|u i|) l (𝓝 0)) :
    Tendsto (fun i => G (p i) (s i)/u i) l (𝓝 0) := by
  have hc : Continuous (fun z : Pack × ℝ => G (unpack z.1) z.2) := by
    unfold unpack G; fun_prop
  have hh := hc.continuousAt.tendsto.comp ((scaled_limit hp hu).prodMk_nhds hs)
  rw [show G (unpack 0) t = 0 by simp [G,unpack]] at hh
  simp_rw [← scale_G]
  exact hh

theorem regular_lim (hp : Tendsto (pack ∘ p) l (𝓝 0)) (hs : Tendsto s l (𝓝 t))
    (hu : ∀ᶠ i in l, u i ≠ 0)
    (hg : ∀ n : ℕ, n ≤ 3 → Tendsto (fun i => Bottom.size (p i)/|u i ^ n|) l (𝓝 0)) :
    Tendsto (fun i => Fu (p i) (s i) (u i)) l (𝓝 (-1)) ∧
    Tendsto (fun i => Fuu (p i) (s i) (u i)) l (𝓝 0) := by
  have hc : Continuous (fun z : Pack × ℝ =>
      (M (unpack z.1) z.2,m₁ (unpack z.1) z.2,H (unpack z.1) z.2)) := by
    simp only [unpack,M,m₁,H,G,P]; fun_prop
  have hl := hc.continuousAt.tendsto.comp (hp.prodMk_nhds hs)
  have ht : Tendsto (fun i => (M (p i) (s i),m₁ (p i) (s i),H (p i) (s i))) l (𝓝 (1,1,t)) := by
    convert! hl using 2
    simp [M,m₁,H,P,G,unpack]
  have he (n : ℕ) (hn : n ≤ 3) := scaled_G_limit hp hs (hg n hn)
  have h₁ := he 1 (by decide)
  simp only [pow_one] at h₁
  have hD : Tendsto (fun i => den (p i) (s i) (u i)/u i) l (𝓝 1) := by
    have h₀ := ht.fst_nhds.add h₁
    rw [add_zero] at h₀
    apply h₀.congr'
    filter_upwards [hu] with i hi
    simp only [den,add_div,mul_div_cancel_right₀ _ hi]
  have h₂ := (ht.snd_nhds.fst_nhds.neg.div ht.fst_nhds one_ne_zero).sub
    (((he 2 (by decide)).mul ht.snd_nhds.snd_nhds).div (ht.fst_nhds.mul (hD.pow 2)) (by norm_num))
  have h₃ := ((((he 3 (by decide)).const_mul 2).mul ht.snd_nhds.snd_nhds).div
    (hD.pow 3) (by norm_num))
  norm_num at h₂ h₃
  constructor
  · apply h₂.congr'
    filter_upwards [hu] with i hi
    simp only [Fu,div_pow]
    field_simp
  apply h₃.congr'
  filter_upwards [hu] with i hi
  simp only [Fuu,div_pow,Pi.div_apply]
  field_simp

theorem uniform_jets {a : ι → ℝ} {w : ι → ℝ → ℝ} {I : ι → Set ℝ} {K c : ℝ}
    (hp : Tendsto (pack ∘ p) l (𝓝 0)) (ha : Tendsto a l (𝓝 0)) (hc : 0 < c)
    (hu : ∀ᶠ i in l, 0 < a i ∧ Bottom.size (p i) ≤ a i^4 ∧
      ∀ s ∈ I i, |s| ≤ K ∧ c*a i ≤ |w i s|) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ s ∈ I i, |Fu (p i) s (w i s) + 1| ≤ η ∧ |Fuu (p i) s (w i s)| ≤ η := by
  apply along_choices (P := fun i s => s ∈ I i)
  intro f hf hs
  have he := ((hf.eventually hu).and hs).mono fun z hi =>
    (show 0 < a z.1 ∧ Bottom.size (p z.1) ≤ a z.1^4 ∧ |z.2| ≤ K ∧ c*a z.1 ≤ |w z.1 z.2|
      from ⟨hi.1.1,hi.1.2.1,hi.1.2.2 z.2 hi.2⟩)
  obtain ⟨s,ht⟩ := finite_limit (f := @Prod.snd ι ℝ) (K := K) (he.mono fun _ hi => hi.2.2.1)
  obtain ⟨h₁,h₂⟩ := regular_lim (p := p ∘ Prod.fst) (u := uncurry w) (hp.comp hf) ht
    (he.mono fun _ hi => abs_pos.mp ((mul_pos hc hi.1).trans_le hi.2.2.2))
    (fun _ hn => scale_bound (ha.comp hf) hc
      (he.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.2⟩) hn)
  have h₃ := (h₁.add_const 1).abs
  have h₄ := h₂.abs
  rw [neg_add_cancel,abs_zero] at h₃
  rw [abs_zero] at h₄
  exact ((h₃.eventually_lt_const hη).and (h₄.eventually_lt_const hη)).mono
    fun _ hi => ⟨hi.1.le,hi.2.le⟩

end DH5.Finite
end
