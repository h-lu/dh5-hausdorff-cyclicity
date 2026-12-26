module

public import Solution.LaneShot

/-! ### The large negative abscissa after the upper passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

def edge (p : Params) (c : ℝ) (Γ : Orbit) (s : ℝ) :=
  Sky.point p c s (Sky.graph p c Γ s)

theorem edge_eq {p : Params} {c : ℝ} {Γ : Orbit} (gs : GSimple p c) (s : ℝ) :
    x p c (edge p c Γ s) = -s*Real.exp (Sky.graph p c Γ s)-h p c ∧
      y p c (edge p c Γ s) = 1+Real.exp (Sky.graph p c Γ s) :=
  Sky.coordinates gs _ _

variable {p : ℕ → Params} {c : ℕ → ℝ} {Γ : ℕ → Orbit} {M : ℝ} (e : Along p Γ c)
include e

theorem Along.exit_gain (hm : 4 ≤ M) :
    ∃ a > 0, ∀ᶠ i in atTop, a ≤ (p i).ε * Sky.graph (p i) (c i) (Γ i) M := by
  obtain ⟨δ,hδ,hz⟩ := e.zones hm
  obtain ⟨d,hd,he⟩ := e.expansion hm
  have hh := e.seq.norm.2.1.mul_const (Real.log (256*δ))
  rw [zero_mul] at hh
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hz,he,hh.eventually_const_lt (neg_lt_zero.mpr (half_pos hd))]
    with i hi ha hb
  have hc := Real.log_le_log (show 0 < 256*δ by positivity) hi.initial
  rw [Real.log_exp] at hc
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hc (e.seq.norm.1 i).le]

theorem Along.exit (hm : 4 ≤ M) :
    Tendsto (fun i => Sky.graph (p i) (c i) (Γ i) M) atTop atTop := by
  obtain ⟨a,ha,hb⟩ := e.exit_gain hm
  apply tendsto_atTop.2
  intro b
  have ht := e.seq.norm.2.1.mul_const b
  rw [zero_mul] at ht
  filter_upwards [hb,ht.eventually_lt_const ha] with i hi hh
  exact le_of_mul_le_mul_left (hh.le.trans hi) (e.seq.norm.1 i)

theorem Along.axis (hm : 4 ≤ M) :
    ∀ᶠ i in atTop, Real.exp (Sky.graph (p i) (c i) (Γ i) M) ≤
      -1*x (p i) (c i) (edge (p i) (c i) (Γ i) M) := by
  filter_upwards [e.simple,(e.exit hm).eventually (eventually_ge_atTop 0),
    e.lim.height.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with i hi hj hk
  have hh := Real.one_le_exp_iff.mpr hj
  rw [(edge_eq hi M).1]
  linarith only [mul_le_mul_of_nonneg_right hm (Real.exp_pos (Sky.graph (p i) (c i) (Γ i) M)).le,hh,hk]

theorem Along.far (hm : 4 ≤ M) :
    Tendsto (fun i => -1*x (p i) (c i) (edge (p i) (c i) (Γ i) M)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [e.axis hm,(Real.tendsto_exp_atTop.comp (e.exit hm)).eventually
    (eventually_ge_atTop b)] with _ hi hj
  exact hj.trans hi

theorem Along.scaled_edge (hm : 1000000 ≤ M) :
    ∀ᶠ i in atTop, Lane.scaled (p i) (c i) (-1) (edge (p i) (c i) (Γ i) M) ≤ 2*Lane.tiny := by
  have h₁ : 4 ≤ M := by linarith only [hm]
  filter_upwards [e.simple,(e.far h₁).eventually (eventually_ge_atTop 10),
    (Real.tendsto_exp_atTop.comp (e.exit h₁)).eventually (eventually_ge_atTop 10),
    e.lim.height.eventually_const_lt (by norm_num : (-1:ℝ)<0)] with i hi hj hk hl
  let z := edge (p i) (c i) (Γ i) M
  let r := Lane.logX (p i) (c i) (-1) z
  have he : Real.exp r = -1*x (p i) (c i) z :=
    Real.exp_log ((by norm_num : (0:ℝ)<10).trans_le hj)
  have ht : 10 ≤ Real.exp (Sky.graph (p i) (c i) (Γ i) M) := hk
  have hu : 10 ≤ Real.exp r := hj.trans_eq he.symm
  have hv : Lane.v r ≤ 1/10 := by
    rw [Lane.v,Real.exp_neg,← one_div]; exact one_div_le_one_div_of_le (by norm_num) hu
  have hx : 4/5 ≤ Lane.m r := by
    have := Lane.vp r
    rw [Lane.m,← one_div,le_div_iff₀ (by positivity)]
    linarith only [hv]
  change y (p i) (c i) z/Lane.ρ r ≤ _
  rw [div_le_iff₀ (Lane.ρp _),Lane.tiny]
  have hw := mul_le_mul_of_nonneg_left hx (Real.exp_pos r).le
  change Real.exp r*(4/5) ≤ Lane.ρ r at hw
  rw [he] at hw
  unfold z at hw ⊢
  rw [(edge_eq hi M).1] at hw
  rw [(edge_eq hi M).2]
  linarith only [hw,ht,hl,mul_le_mul_of_nonneg_right hm (Real.exp_pos (Sky.graph (p i) (c i) (Γ i) M)).le]

end DH5.Line
end
