module

public import Solution.RegularData

/-! ### Necessary upper bound for the time difference -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {q : Data} {μ K ω x D : ℝ} {d : Shot} {g y : ℝ → ℝ}

theorem amp_range (e : Estimate q μ K ω d g x y D) :
    amplitude μ d g x D ∈ Icc (1/2:ℝ) 2 := by
  have hp := e.sh.zero.bound
  have hw := e.sh.toNarrow.small
  unfold cap at hw
  unfold tiny at hp
  constructor <;> linarith only [(abs_le.mp e.amp.1).1,(abs_le.mp e.amp.1).2,
    (abs_le.mp hp).1,(abs_le.mp hp).2,hw]

theorem amplitude_log (e : Estimate q μ K ω d g x y D) :
    Real.log (amplitude μ d g x D) =
      Real.log D+logD g x-(Real.log (ρ (d.r 0))+Real.log (d.w 0)-d.T-Real.log (μ^2)) := by
  have hp := e.sh.zero.pos
  have hu := e.sh.basic.pos
  rw [amplitude,Real.log_div (mul_pos e.dpos (neg_pos.mpr e.slope)).ne' e.raw_pos.ne',
    Real.log_mul e.dpos.ne' (neg_pos.mpr e.slope).ne',raw,
    Real.log_div (by unfold free; have := ρp (d.r 0); positivity) (pow_pos hu 2).ne',free,
    Real.log_mul (mul_pos (ρp _) hp).ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul (ρp _).ne' hp.ne',logD]
  ring

theorem amplitude_bound (e : Estimate q μ K ω d g x y D) :
    |Real.log D+logD g x-(Real.log (ρ (d.r 0))+Real.log (d.w 0)-d.T-Real.log (μ^2))| ≤ 1 := by
  rw [← amplitude_log e,abs_le]
  have h := amp_range e
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr e.amplitude_pos)
  rw [Real.log_inv] at hh
  have hv : (amplitude μ d g x D)⁻¹ ≤ 2 := by
    rw [← one_div,div_le_iff₀ e.amplitude_pos]; linarith only [h.1]
  constructor <;> linarith only [hh,hv,Real.log_le_sub_one_of_pos e.amplitude_pos,h.2]

theorem rho_log {x y : ℝ} (h : x ≤ y) :
    Real.log (ρ y)-Real.log (ρ x) ≤ 2*(y-x) := by
  have hd := Core.upper (f := fun t => Real.log (ρ t)) (K := 2) h (by
    intro t _
    refine ⟨_,(ρ_d t).log (ρp _).ne',?_⟩
    rw [mul_div_cancel_right₀ _ (ρp _).ne']; exact ll _)
  rwa [mul_comm] at hd

section
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}
    {y Y : ℕ → ℝ → ℝ} {D E : ℕ → ℝ}
variable (e : Complete l p c Γ z k K M B j x d t f g u y Y D E)
include e

theorem Complete.time : ∃ C ≥ 1, ∀ᶠ i in l, (d i).T-(t i).T ≤
    C+2*(y i 0-Y i 0)+Real.log (E i)-Real.log (D i) := by
  obtain ⟨C,hC,hb⟩ := e.bridge
  refine ⟨C+10+1920*M⁻¹,by linarith only [e.wp,hC],?_⟩
  filter_upwards [e.neg,e.pos,e.comparison,e.jets,hb,
    e.separation.eventually (eventually_ge_atTop 0),e.start,e.R.slide,e.R.mouth]
    with i hi hj hk hh ht hs ha hr hm
  have h₀ : |gainLog p c Γ K i| ≤ C := ht.first
  have h₁ : Real.log (vel u x i) ≤ 1 :=
    (Real.log_le_sub_one_of_pos hh.1).trans (by linarith only [hh.2.1])
  have h₂ : Real.log ((d i).w 0)-Real.log ((t i).w 0) ≤ 3 := by
    have hp := hi.sh.zero.pos
    have hw := hj.sh.zero.pos
    rw [← Real.log_div hp.ne' hw.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hp hw)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ hw,hr.height]
    linarith only [hi.sh.toNarrow.start,hm.lower]
  have h₃ := rho_log (show (t i).r 0 ≤ (d i).r 0 from sub_nonneg.mp hs)
  have h₄ : lg g x i ≤ lg f (left p c Γ M) i+gainLog p c Γ K i+Real.log (vel u x i) := hk.1
  unfold lg at h₄
  linarith only [h₃,h₄,h₂,h₁,(abs_le.mp h₀).2,ha.1,ha.2,
    (abs_le.mp hi.start).1,(abs_le.mp hj.start).2,(abs_le.mp (amplitude_bound hi)).2,
    (abs_le.mp (amplitude_bound hj)).1]

end

end DH5.Line.Regular
end
