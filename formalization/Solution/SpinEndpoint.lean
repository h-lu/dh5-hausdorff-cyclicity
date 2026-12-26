module

public import Solution.SpinVariation

/-! ### Moving hitting time and the sign of the angle derivative -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

open Variation

theorem moving_time {u : ℝ → ℝ → Point} {τ : ℝ → ℝ} {β T : ℝ} {v : Point}
    (hc : ContDiffAt ℝ 2 (uncurry u) (T,β)) (ht : C2 τ β) (he : τ β = T)
    (hd : HasDerivAt (fun r => u r β) v T) :
    HasDerivAt (fun s => u (τ s) s) (deriv τ β • v+V u T β) β := by
  subst T
  have hh := hc.differentiableAt (by norm_num)
  have h := hh.hasFDerivAt.comp_hasDerivAt (f := fun s => (τ s,s)) β (ht.d.prodMk (hasDerivAt_id' β))
  rw [show (deriv τ β,(1:ℝ)) = deriv τ β • ((1:ℝ),(0:ℝ))+((0:ℝ),(1:ℝ)) by ext <;> simp,
    map_add,map_smul,← hd.unique (dt hh),← (dx hh).deriv] at h
  exact h

variable {X : QuadField} {m p : Point} {σ β T : ℝ} {C : Orbit} {P τ : ℝ → ℝ}

theorem spin_endpoint (hs : sense σ) (ho : oriented (spin X σ β) m σ C) (hp : p ∈ C)
    (hr : ∃ γ, γ 0 = p ∧ IsMinimalPeriodParam (spin X σ β) C γ T)
    (hc : C2 P β) (ht : C2 τ β) (he : τ β = T)
    (hh : ∀ᶠ z in 𝓝 β, Travel (spin X σ z) p (sectionPoint m p (P z)) (τ z)) :
    deriv P β < 0 := by
  obtain ⟨γ,h₀,hm⟩ := hr
  have hT := hm.1
  have hh' := hm.2.1
  obtain ⟨φ⟩ := exists_quadFlow (X₀ := spin X σ β) (a := -1) (b := T+1) (by norm_num)
    (by linarith) h₀ (fun t _ => hh' t)
  let u := fun t z => φ.flow (spin X σ z,p) t
  have hi (t) (h : t ∈ Icc 0 T) : t ∈ Ioo (-1:ℝ) (T+1) :=
    ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hcs (t) (h : t ∈ Icc 0 T) : ContDiffAt ℝ 2 (uncurry u) (t,β) := by
    have hg : ContDiffAt ℝ 2 (fun z : Point => (z.1,spin X σ z.2,p)) (t,β) :=
      contDiffAt_fst.prodMk (((spin_smooth X σ β).comp (f := Prod.snd) (t,β) contDiffAt_snd).prodMk contDiffAt_const)
    exact ((φ.flow_joint_contDiffAt t (hi t h)).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).comp (t,β) hg
  have hz := ((spin_cont X σ).tendsto β).prodMk_nhds (tendsto_const_nhds (x := p))
  have hd := hz.eventually φ.flow_hasDerivAt
  have hv := hz.eventually φ.flow_zero
  have hx (t) (h : t ∈ Icc 0 T) : u t β = γ t :=
    φ.flow_self t (Ioo_subset_Icc_self (hi t h))
  have hy := right_mem_Icc.mpr hT.le
  have hT' : u T β = p := (hx T hy).trans (by simpa [h₀] using hm.2.2.1 0)
  have ha := spin_variation (u := u) (X := X) hs hT hv hcs
    (hd.mono fun _ h t ht => h _ (hi _ ht)) (fun t h => by
      rw [hx t h]
      exact (ho.2 _ (hm.2.2.2.1.symm ▸ mem_range_self t)).nonzero)
  rw [hT'] at ha
  have hk : (fun s => u (τ s) s) =ᶠ[𝓝 β] fun s => sectionPoint m p (P s) := by
    filter_upwards [hd,hv,hh,ht.continuousAt.tendsto.eventually_lt_const
      (show τ β < T+1 by rw [he]; linarith)] with z hd' hv' hh' hk'
    exact Travel.unique ⟨hh'.1,fun t => u t z,fun t h =>
      hd' t ⟨by linarith only [h.1],h.2.trans_lt hk'⟩,hv',rfl⟩ hh'
  have hde := moving_time (v := (spin X σ β).eval (u T β)) (hcs T hy) ht he (hd.self_of_nhds T (hi T hy))
  rw [hT'] at hde
  have heq := hde.unique ((((hc.d.smul_const (p-m)).const_add p)).congr_of_eventuallyEq hk)
  have hneg : 0 < -(deriv P β)*(σ*det2 (p-m) ((spin X σ β).eval p)) := by
    rw [eq_sub_iff_add_eq'.mpr heq] at ha
    convert ha using 1
    dsimp [det2]; ring
  exact neg_pos.mp (pos_of_mul_pos_left hneg (ho.2 _ hp).le)

end DH5
end
