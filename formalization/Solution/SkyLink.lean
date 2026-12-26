module

public import Solution.SkyCut

/-! ### Passage between the upper cuts in logarithmic abscissas -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

def fwd (p : Params) (c M : ℝ) := linLog M⁻¹ (M⁻¹*h p c)
def bwd (p : Params) (c M : ℝ) := linLog M (h p c)
variable {p : Params} {Γ : Orbit} {c M : ℝ}

theorem fwd_jet (hm : 0 < M) (hh : 0 < size p c Γ 1 M) :
    let r := place p c Γ 1 M
    let A := Real.exp (Sky.graph p c Γ (-M))
    C2 (fwd p c M) r ∧ 0 < deriv (fwd p c M) r ∧
      A*(deriv (fwd p c M) r-1) = -M⁻¹*h p c ∧ A*bend (fwd p c M) r = M⁻¹*h p c := by
  intro r A
  have he : M⁻¹*Real.exp r+M⁻¹*h p c = A := by
    unfold r A
    rw [place,Real.exp_log hh,← mul_add,(sizes _ _ _ _).1,sub_add_cancel,
      inv_mul_cancel_left₀ hm.ne']
  have hp : 0 < A := Real.exp_pos _
  obtain ⟨h₁,h₂,h₃,h₄⟩ := linLog_jet (inv_pos.mpr hm) (he.symm ▸ hp)
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [fwd,h₃,he,mul_div_cancel₀ _ hp.ne',neg_mul]
  rw [fwd,h₄,he,mul_div_cancel₀ _ hp.ne']

theorem bwd_jet (hm : 0 < M) (hh : 0 < size p c Γ (-1) M) :
    let r := Sky.graph p c Γ M
    let A := size p c Γ (-1) M
    C2 (bwd p c M) r ∧ 0 < deriv (bwd p c M) r ∧
      A*(deriv (bwd p c M) r-1) = -h p c ∧ A*bend (bwd p c M) r = h p c := by
  rw [(sizes _ _ _ _).2] at hh ⊢
  obtain ⟨h₁,h₂,h₃,h₄⟩ := linLog_jet hm hh
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [bwd,h₃,mul_div_cancel₀ _ hh.ne']
  rw [bwd,h₄,mul_div_cancel₀ _ hh.ne']

theorem up_link (gs : GSimple p c) (hc : marked (normalField p) 0 Γ)
    (hm : 0 < M) (hr : 0 < size p c Γ 1 M) (hl : 0 < size p c Γ (-1) M) :
    let x := place p c Γ 1 M
    let y := place p c Γ (-1) M
    let a := Sky.graph p c Γ (-M)
    let b := Sky.graph p c Γ M
    let f := fwd p c M
    let g := Sky.out p c M
    let k := bwd p c M
    Route (normalField p) (cut p c 1 M) (cut p c (-1) M) x (up p c M) ∧ up p c M x = y ∧
    0 < deriv (up p c M) x ∧ deriv (up p c M) x = (deriv k b*deriv g a)*deriv f x ∧
    bend (up p c M) x = (bend k b*deriv g a+bend g a)*deriv f x+bend f x := by
  intro x y a b f g k
  have ht := Sky.effect gs hc hm
  have h₁ : f x = a := front hm hr
  have h₂ : g a = b := ht.endpoint
  have h₃ : k b = y := back_eq _ _ _ _
  have hs : C2 f x := (fwd_jet hm hr).1
  have hu : C2 g (f x) := by rw [h₁]; exact ht.route.1
  have hv : C2 k (g (f x)) := by rw [h₁,h₂]; exact (bwd_jet hm hl).1
  have hfp : 0 < deriv f x := (fwd_jet hm hr).2.1
  have hgp : 0 < deriv g (f x) := by rw [h₁]; exact ht.pos
  have hkp : 0 < deriv k (g (f x)) := by rw [h₁,h₂]; exact (bwd_jet hm hl).2.1
  have hq : C2 (g ∘ f) x := hu.comp _ hs
  have hh : 0 < deriv (g ∘ f) x := by rw [d_comp hu hs]; exact mul_pos hgp hfp
  have hd : deriv (up p c M) x = deriv k (g (f x))*deriv (g ∘ f) x := d_comp hv hq
  refine ⟨?_,?_,hd.symm ▸ mul_pos hkp hh,?_,?_⟩
  · apply ht.route.reparam hs h₁ (hv.comp (f := g ∘ f) x hq)
    · have hpos : 0 < Real.exp x+h p c := by
        unfold x; rw [place,Real.exp_log hr,(sizes _ _ _ _).1,sub_add_cancel]; positivity
      exact (((Real.hasDerivAt_exp x).add_const _).continuousAt.tendsto.eventually_const_lt hpos).mono
        fun _ h => frontlin hm h
    have ht' : Tendsto (g ∘ f) (𝓝 x) (𝓝 b) := by
      simpa only [comp_apply,h₁,h₂] using hq.continuousAt.tendsto
    have hh' : 0 < M*Real.exp b+h p c := hl.trans_eq (sizes _ _ _ _).2
    exact (((ht'.rexp.const_mul M).add_const _).eventually_const_lt hh').mono
      fun _ h => backlin hm h
  · exact (show k (g (f x)) = y by rw [h₁,h₂,h₃])
  · rw [hd,d_comp hu hs,h₁,h₂,mul_assoc]
  change bend (k ∘ g ∘ f) x = _
  rw [bend_comp (f := g ∘ f) hv hq hkp.ne' hh.ne',bend_comp hu hs hgp.ne' hfp.ne',
    d_comp hu hs,comp_apply,h₁,h₂]
  ring

end DH5.Line
end
