module

public import Solution.SkySeries
public import Solution.Selection

/-! ### First and second derivatives in the logarithmic section coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Sky

variable {p : Params} {c M δ : ℝ} {Γ : Orbit}

theorem jet_bound {K : ℝ} (hp : 0 < K)
    (e : Zone p c Γ M δ)
    (ht : ∀ s ∈ Icc (-M) M, |error p c s| ≤ K * floor M δ)
    (hs : K*(2*M) ≤ 256*δ) :
    let x := graph p c Γ (-M)
    |Real.exp x*(deriv (out p c M) x-1)| ≤ 2*K*(2*M) ∧
      |Real.exp x*bend (out p c M) x| ≤ Real.exp 1*K*(2*M) := by
  let x := graph p c Γ (-M)
  have hx := Real.exp_pos x
  have hm : 0 < M := by linarith only [e.width]
  have hq := effect e.root e.mark hm
  have hl : |M- -M| = 2*M := by rw [sub_neg_eq_add,abs_of_pos (by positivity)]; ring
  have ht' (s : ℝ) (hi : s ∈ uIcc (-M) M) :
      |Fr p c s (graph p c Γ s)| ≤ K/Real.exp x := by
    rw [uIcc_of_le (neg_lt_self hm).le] at hi
    rw [le_div_iff₀ hx,mul_comm]
    exact (e.errors hi).trans ((div_le_iff₀ (floor_pos M e.pos)).mpr (ht s hi))
  have hv : K/Real.exp x*|M- -M| ≤ 1 := by
    rw [hl,div_mul_eq_mul_div,div_le_iff₀ hx,one_mul]; exact hs.trans e.initial
  dsimp only
  constructor
  · rw [hq.first,abs_mul,abs_of_pos hx]
    have hi := Scalar.short_integral ht'
    apply (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le (hi.trans hv)) hx.le).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi
      (by norm_num : (0:ℝ) ≤ 2)) hx.le).trans
    rw [hl]; change Real.exp x * _ ≤ _
    field_simp
    exact le_rfl
  rw [hq.second,abs_mul,abs_of_pos hx]
  have hi (s : ℝ) (h : s ∈ uIcc (-M) M) :
      |Frr p c s (graph p c Γ s)*Real.exp (∫ z in (-M)..s, Fr p c z (graph p c Γ z))| ≤
        K/Real.exp x * Real.exp 1 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((second_le e.root _ _).trans (ht' s h))
      ((Scalar.partial_amplitude ht' (by positivity) h).trans (Real.exp_le_exp.mpr hv))
      (Real.exp_pos _).le (by positivity)
  apply (mul_le_mul_of_nonneg_left (Scalar.short_integral hi) hx.le).trans
  rw [hl]; change Real.exp x * _ ≤ _
  field_simp
  exact le_rfl

variable {P : ℕ → Params} {c₀ : ℕ → ℝ} {Ω : ℕ → Orbit}

theorem jets (e : Along P Ω c₀) (hm : 4 ≤ M) :
    let x := fun i => graph (P i) (c₀ i) (Ω i) (-M)
    let f := fun i => out (P i) (c₀ i) M
    Tendsto (fun i => Real.exp (x i)*(deriv (f i) (x i)-1)) atTop (𝓝 0) ∧
    Tendsto (fun i => Real.exp (x i)*bend (f i) (x i)) atTop (𝓝 0) := by
  obtain ⟨δ,hd,hz⟩ := e.zones hm
  have hM : 0 < M := by linarith only [hm]
  have hh (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in atTop,
      let x := graph (P i) (c₀ i) (Ω i) (-M)
      let f := out (P i) (c₀ i) M
      |Real.exp x*(deriv f x-1)| ≤ ε ∧ |Real.exp x*bend f x| ≤ ε := by
    let k := min (256*δ) (min (ε/2) (ε/Real.exp 1))/(2*M)
    have hk : 0 < k := by unfold k; positivity
    have hr : k*(2*M) = min (256*δ) (min (ε/2) (ε/Real.exp 1)) := div_mul_cancel₀ _ (by positivity)
    have ht : k*(2*M) ≤ 256*δ := hr.le.trans (min_le_left _ _)
    have hv := hr.le.trans (min_le_right _ _)
    filter_upwards [hz,e.proximity M _ (mul_pos hk (floor_pos M hd))] with i hi hj
    obtain ⟨h₁,h₂⟩ := jet_bound hk hi (fun s hs => (hj s hs).2) ht
    exact ⟨h₁.trans (by linarith only [hv.trans (min_le_left _ _)]),
      h₂.trans (by linarith only [(le_div_iff₀ (Real.exp_pos _)).mp (hv.trans (min_le_right _ _))])⟩
  exact ⟨absolute_zero (fun ε he => (hh ε he).mono fun _ hi => hi.1),
    absolute_zero (fun ε he => (hh ε he).mono fun _ hi => hi.2)⟩

end DH5.Line.Sky
end
