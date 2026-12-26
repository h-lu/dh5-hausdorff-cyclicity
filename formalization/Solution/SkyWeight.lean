module

public import Solution.SkyLink

/-! ### Propagation of weighted small errors through upper transitions -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

structure Close (R d b : ℕ → ℝ) : Prop where
  first : Tendsto (fun i => R i*(d i-1)) atTop (𝓝 0)
  second : Tendsto (fun i => R i*b i) atTop (𝓝 0)

namespace Close
variable {R S d b e c : ℕ → ℝ}

theorem change (h : Close R d b) {x : ℝ} (hs : Tendsto (fun i => S i/R i) atTop (𝓝 x))
    (hp : ∀ᶠ i in atTop, 0 < R i) : Close S d b := by
  have h₁ := hs.mul h.first
  have h₂ := hs.mul h.second
  rw [mul_zero] at h₁ h₂
  constructor
  · apply h₁.congr'; filter_upwards [hp] with i hi; field_simp
  apply h₂.congr'; filter_upwards [hp] with i hi; field_simp

theorem plain (h : Close R d b) {x : ℝ} (hx : 0 < x)
    (hp : ∀ᶠ i in atTop, x ≤ R i) :
    Tendsto d atTop (𝓝 1) ∧ Tendsto b atTop (𝓝 0) := by
  have hf {f : ℕ → ℝ} (hh : Tendsto (fun i => R i*f i) atTop (𝓝 0)) :
      Tendsto f atTop (𝓝 0) := by
    apply abs_bound_zero (f := fun i => |R i*f i| /x)
    · simpa using hh.abs.div_const x
    filter_upwards [hp] with i hi
    rw [le_div_iff₀ hx,abs_mul,abs_of_pos (hx.trans_le hi),mul_comm]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  exact ⟨tendsto_sum_zero tendsto_const_nhds (hf (f := fun i => d i-1) h.first),hf h.second⟩

theorem comp (g : Close R e c) (h : Close R d b) {x : ℝ} (hx : 0 < x)
    (hp : ∀ᶠ i in atTop, x ≤ R i) :
    Close R (fun i => e i*d i) (fun i => c i*d i+b i) := by
  have hh := (h.plain hx hp).1
  have h₁ := (g.first.mul hh).add h.first
  have h₂ := (g.second.mul hh).add h.second
  rw [zero_mul,zero_add] at h₁ h₂
  exact ⟨h₁.congr (fun i => by ring),h₂.congr (fun i => by ring)⟩

end Close

abbrev entry (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (M : ℝ) (i : ℕ) :=
  Sky.graph (p i) (c i) (Γ i) (-M)
abbrev leave (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (M : ℝ) (i : ℕ) :=
  Sky.graph (p i) (c i) (Γ i) M
abbrev width (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (σ M : ℝ) (i : ℕ) :=
  size (p i) (c i) (Γ i) σ M
abbrev loc (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit) (σ M : ℝ) (i : ℕ) :=
  place (p i) (c i) (Γ i) σ M

namespace Along
variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {M : ℝ} (e : Along p Γ c)
include e

theorem boost (hm : 4 ≤ M) :
    Tendsto (fun i => leave p c Γ M i-entry p c Γ M i) atTop atTop := by
  obtain ⟨a,ha,hb⟩ := e.expansion hm
  apply tendsto_atTop.2
  intro b
  have ht := e.seq.norm.2.1.mul_const b
  rw [zero_mul] at ht
  filter_upwards [hb,ht.eventually_lt_const ha] with i hi hh
  exact le_of_mul_le_mul_left (hh.le.trans hi) (e.seq.norm.1 i)

theorem enormous (hm : 4 ≤ M) : Tendsto (width p c Γ (-1) M) atTop atTop := by
  apply (e.far hm).congr'
  filter_upwards [e.simple] with i hi
  rw [width,size_eq hi (by norm_num),neg_neg,one_mul]

theorem ratio (hm : 4 ≤ M) :
    Tendsto (fun i => Real.exp (entry p c Γ M i)/width p c Γ (-1) M i) atTop (𝓝 0) := by
  have hl := e.enormous hm
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (e.boost hm))
  have hs := (e.lim.height.div_atTop hl).const_sub 1
  have hM : 0 < M := by linarith only [hm]
  have hv := (ht.mul hs).div_const M
  rw [zero_mul,zero_div] at hv
  apply hv.congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
  simp only [comp_apply,neg_sub,Real.exp_sub]
  field_simp
  rw [width,(sizes _ _ _ _).2]
  unfold leave
  ring

theorem separation (hm : 4 ≤ M) :
    Tendsto (fun i => width p c Γ 1 M i/width p c Γ (-1) M i) atTop (𝓝 0) := by
  have h := ((e.ratio hm).const_mul M).sub (e.lim.height.div_atTop (e.enormous hm))
  rw [mul_zero,sub_zero] at h
  exact h.congr fun i => by rw [← mul_div_assoc,← sub_div,width,width,(sizes _ _ _ _).1]

end Along

end DH5.Line
end
