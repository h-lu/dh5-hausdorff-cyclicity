module

public import Solution.LegSections

/-! ### Selecting separated slopes and allocating the exponential margins -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def nu (b : ℝ) := (b-a)/(a*(1-b))

theorem rate_left {L : Law} (hb : L.b < 1) :
    L.rate (-1) = nu L.b * L.rate 1 := by
  have ha : 0 < a := by norm_num [a]
  have hh := sub_pos.mpr hb
  norm_num [nu,Law.rate]
  field_simp

structure Margin (k b τ κ A ω : ℝ) : Prop where
  params : exampleParameters k a b τ
  upper : b < 3/4
  exponent : 1 < κ
  depth : 0 < A
  scale : 0 < ω
  below : ω < k
  right : ∀ L : Law, L.b = b → L.τ = τ → k < L.rate 1/2*A
  left : ∀ L : Law, L.b = b → L.τ = τ → κ*Real.pi+2*L.rate (-1)*A < ω

variable {k κ ω : ℝ}

theorem margins {δ : ℝ} (hδ : 0 < δ) (hp : Real.pi < k) (hκ : 1 < κ)
    (h₁ : κ*Real.pi < ω) (h₂ : ω < k) :
    ∃ b τ A, |b-a| ≤ δ ∧ |τ| ≤ δ ∧ Margin k b τ κ A ω := by
  have hk := Real.pi_pos.trans hp
  have hω := (mul_pos (one_pos.trans hκ) Real.pi_pos).trans h₁
  have hν : ContinuousAt (fun t => nu (a+t)) 0 := by
    unfold nu a
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    norm_num
  have h0 : nu (a+0) = 0 := by simp [nu]
  have hr : ContinuousAt (fun t => Real.pi/Real.sqrt (1-t)/(1-nu (a+t))) 0 := by
    apply ContinuousAt.div
    · apply ContinuousAt.div
      · fun_prop
      · fun_prop
      norm_num
    · exact continuousAt_const.sub hν
    simp [nu]
  have he := hr.tendsto.eventually_lt_const (show Real.pi/Real.sqrt (1-0)/(1-nu (a+0)) < k
    by simpa only [h0,sub_zero,Real.sqrt_one,div_one])
  have hu := (hν.tendsto.const_mul (8*k)).const_add (κ*Real.pi)
  rw [h0,mul_zero,add_zero] at hu
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min δ (1/4) :=
    (eventually_lt_nhds (lt_min hδ (by norm_num))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hlt,hb,hl,hd⟩ := (eventually_mem_nhdsWithin.and (hh.and
    (((hν.tendsto.eventually_lt_const (h0.trans_lt one_pos)).and
      ((hu.eventually_lt_const h₁).and he)).filter_mono nhdsWithin_le_nhds))).exists
  change 0 < t at ht
  have hsmall := lt_min_iff.mp hlt
  let b := a+t
  have ha : a < b := lt_add_of_pos_right _ ht
  have hb' : b < 3/4 := by unfold b a; linarith only [hsmall.2]
  have hbb : b < 1 := by linarith
  let γ := t*(1-a)*(1-b)
  have hg : 0 < γ := mul_pos (mul_pos ht (by norm_num [a])) (sub_pos.mpr hbb)
  let A := 4*k/γ
  have he' (L : Law) (hL : L.b = b) (hτ : L.τ = t) : L.rate 1*A = 4*k := by
    have hs : L.rate 1 = γ := by simp [Law.rate,hL,hτ,γ]
    rw [hs]
    exact mul_div_cancel₀ _ hg.ne'
  refine ⟨b,t,_,by simpa [b,abs_of_pos ht] using hsmall.1.le,
    by rw [abs_of_pos ht]; exact hsmall.1.le,
    ⟨by norm_num [a],ha,hbb,ht,by linarith only [hsmall.2],hb,hd⟩,
    hb',hκ,show 0 < A by unfold A; positivity,hω,h₂,?_,?_⟩
  · intro L hL hτ
    linarith only [he' L hL hτ,hk]
  intro L hL hτ
  rw [rate_left (hL.trans_lt hbb),hL,mul_assoc, mul_assoc]
  change κ*Real.pi+8*k*nu b < ω at hl
  rw [he' L hL hτ]
  linarith only [hl]

end DH5.Three
end
