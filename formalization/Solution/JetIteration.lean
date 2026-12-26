module

public import Solution.Jet

/-! ### Recovering two derivatives from a finite set of iterates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {f g : ℝ → ℝ} {x : ℝ}

theorem deriv_eq_frequent (hf : HasDerivAt f (deriv f x) x)
    (hg : HasDerivAt g (deriv g x) x) (he : f x = g x) (h : ∃ᶠ t in 𝓝[>] x, f t = g t) :
    deriv f x = deriv g x := by
  apply tendsto_nhds_unique_of_frequently_eq (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  exact h.mono fun t ht => by rw [slope_def_field,slope_def_field,he,ht]

theorem rolle_frequent (hf : C2 f x) (hg : C2 g x) (he : f x = g x)
    (h : ∃ᶠ t in 𝓝[>] x, f t = g t) : ∃ᶠ t in 𝓝[>] x, deriv f t = deriv g t := by
  intro hn
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  obtain ⟨l,r,hr,hk⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  obtain ⟨t,ht,h₀,h₁⟩ := (h.and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min hb hr.2)))).exists
  have hd (s : ℝ) (hs : s ∈ Icc x t) : C2 f s ∧ C2 g s :=
    hk ⟨hr.1.trans_le hs.1,hs.2.trans_lt (lt_min_iff.mp h₁).2⟩
  have hc : ContinuousOn (fun s => f s - g s) (Icc x t) :=
    fun s hs => ((hd s hs).1.continuousAt.sub (hd s hs).2.continuousAt).continuousWithinAt
  obtain ⟨s,hs,hs'⟩ := exists_deriv_eq_zero h₀ hc (by rw [he,ht,sub_self,sub_self])
  obtain ⟨h₁',h₂'⟩ := hd s (Ioo_subset_Icc_self hs)
  rw [deriv_fun_sub h₁'.d.differentiableAt h₂'.d.differentiableAt] at hs'
  exact hb' ⟨hs.1,hs.2.trans (lt_min_iff.mp h₁).1⟩ (sub_eq_zero.mp hs')

theorem dd_eq_frequent (hf : C2 f x) (hg : C2 g x) (he : f x = g x)
    (h : ∃ᶠ t in 𝓝[>] x, f t = g t) : dd f x = dd g x :=
  deriv_eq_frequent hf.dd hg.dd (deriv_eq_frequent hf.d hg.d he h) (rolle_frequent hf hg he h)

theorem C2.iterate (hf : C2 f x) (hx : f x = x) (k : ℕ) : C2 f^[k] x := by
  induction k with
  | zero => exact contDiffAt_id
  | succ k ih =>
    rw [iterate_succ']
    exact (show C2 f (f^[k] x) by rw [iterate_fixed hx]; exact hf).comp x ih

theorem d_iterate (hf : C2 f x) (hx : f x = x) (k : ℕ) :
    deriv f^[k] x = (deriv f x)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ,d_comp (by rw [hx]; exact hf.iterate hx k) hf,hx,ih,pow_succ]

theorem dd_iterate (hf : C2 f x) (hx : f x = x) (hd : deriv f x = 1) (k : ℕ) :
    dd f^[k] x = (k:ℝ)*dd f x := by
  induction k with
  | zero => simp [dd]
  | succ k ih =>
    rw [iterate_succ,dd_comp (by rw [hx]; exact hf.iterate hx k) hf,hx,ih,
      d_iterate hf hx,hd,one_pow,Nat.cast_succ]
    ring

theorem jets_of_iterates (hf : C2 f x) (hg : C2 g x) (he : f x = x) (hh : g x = x)
    {N : ℕ} (hp : ∀ᶠ t in 𝓝 x, ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ g t = f^[k] t) :
    ∃ k : ℕ, 0 < k ∧ deriv g x = (deriv f x)^k ∧
      (deriv f x = 1 → dd g x = (k:ℝ)*dd f x) := by
  have hv : ∃ᶠ t in 𝓝[>] x, ∃ k : Set.Ioc (0:ℕ) N, g t = f^[k.val] t := by
    apply Eventually.frequently
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds] with t ht
    obtain ⟨k,hk,hk',he⟩ := ht
    exact ⟨⟨k,hk,hk'⟩,he⟩
  obtain ⟨k,hk⟩ := frequently_exists.mp hv
  have hc := hf.iterate he k
  have h₀ := hh.trans (iterate_fixed he k.val).symm
  exact ⟨k,k.property.1,(deriv_eq_frequent hg.d hc.d h₀ hk).trans (d_iterate hf he k),
    fun hd => (dd_eq_frequent hg hc h₀ hk).trans (dd_iterate hf he hd k)⟩

end DH5
end
