module

public import Solution.LowerReference

/-! ### Uniform polynomial estimates on the regular finite intervals -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Chart

theorem polynomial {p : Params} {c s : ℝ} (hc : |c| ≤ 2) (hs : |s| ≤ 64) :
    |Q p c s| ≤ 5000*Bottom.size p ∧ |G p s| ≤ 300000*Bottom.size p := by
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) hs 3
  have hv : |s+c| ≤ 66 := (abs_add_le _ _).trans (by linarith only [hc,hs])
  have hw : |s^2+c*s+c^2| ≤ 5000 := by
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_pow,abs_pow,abs_mul]
    linarith only [h₂,h₃,mul_le_mul hc hs (abs_nonneg _) (by norm_num)]
  unfold Q G Bottom.size
  have ha := abs_nonneg p.a₀
  have hb := abs_nonneg p.a₁
  have he := abs_nonneg p.a₂
  have hd := abs_nonneg p.δ
  constructor
  · apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_add_le _ _) _).trans
    rw [abs_mul,abs_mul]
    linarith only [ha,hb,he,mul_le_mul_of_nonneg_left hv he,mul_le_mul_of_nonneg_left hw hd]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans
  simp only [abs_mul,abs_pow]
  linarith only [ha,hb,he,hd,mul_le_mul_of_nonneg_left hs hb,
    mul_le_mul_of_nonneg_left h₃ he,mul_le_mul_of_nonneg_left h₄ hd]

theorem J_lim {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ}
    (h : Sequence p C 0) (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun i => J (p i) (c i)) atTop (𝓝 1) := by
  have hd := h.lim_D (Or.inl rfl) hc
  have hm := ((h.norm.2.1.pow 2).mul (hc.pow 2)).const_add 1
  norm_num at hd hm
  simpa only [div_one] using! hd.div hm one_ne_zero

theorem N_lim {ι : Type*} {l : Filter ι} {p : ι → Params} {c x : ι → ℝ} {r : ℝ}
    (hp : Tendsto (Upper.pack ∘ p) l (𝓝 0)) (hc : Tendsto c l (𝓝 1))
    (hx : Tendsto x l (𝓝 r)) : Tendsto (fun i => N (p i) (c i) (x i)) l (𝓝 1) := by
  have hh : Continuous (fun z : Upper.Pack × ℝ × ℝ => N (Upper.unpack z.1) z.2.1 z.2.2) := by
    simp only [N,D_eq,E,Upper.unpack]; fun_prop
  have ht := hh.continuousAt.tendsto.comp (hp.prodMk_nhds (hc.prodMk_nhds hx))
  convert! ht using 2
  norm_num [N,E,D_eq,Upper.unpack]

theorem low_lim {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ}
    (h : Sequence p C 0) (hc : Tendsto c atTop (𝓝 1)) :
    ∀ᶠ i in atTop, low (p i) (c i) (-Bottom.a) ∈ Bottom.inputs ∧
      ∀ t ∈ Icc (-Bottom.a) Bottom.a, 1/2 ≤ N (p i) (c i) t := by
  have hl := (J_lim h hc).mul ((hc.mul_const (-Bottom.a)).const_add 1)
  rw [one_mul,one_mul,← sub_eq_add_neg] at hl
  refine (hl.eventually (isOpen_Ioo.mem_nhds (show 1-Bottom.a ∈ Bottom.inputs by
    norm_num [Bottom.inputs,Bottom.a]))).and ?_
  apply along_choices (P := fun _ t => t ∈ Icc (-Bottom.a) Bottom.a)
  intro u hu ht
  obtain ⟨r,hr⟩ := finite_limit (f := @Prod.snd ℕ ℝ) (K := Bottom.a)
    (ht.mono fun _ hi => abs_le.mpr hi)
  have he := N_lim (p := p ∘ Prod.fst) ((Upper.pack_limit h).comp hu) (hc.comp hu) hr
  exact (he.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)).mono fun _ hi => hi.le

end DH5.Guide
end
