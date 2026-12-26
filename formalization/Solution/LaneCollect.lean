module

public import Solution.LanePrepare

/-! ### Uniform estimates on either side of a regular passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}

theorem Trip.estimates (e : Trip l p c Γ σ K ω j x d g)
    (s : Core.Series l p c Γ 0 1 0 z k) (hs : σ^2 = 1) (hw : ω ≤ cap)
    (hj : ∀ᶠ i in l, Line.j (p i) (c i) = unit (p i) (c i)^2)
    (hh : ∀ᶠ i in l, |h (p i) (c i)| / unit (p i) (c i)^3 ≤
      Real.exp (-(9/10*(d i).T)))
    (ht : ∀ᶠ i in l, Tilt (j i) (x i) ω) :
    ∀ᶠ i in l, ∃ y D, Estimate (cfg p c σ i) (unit (p i) (c i)) K ω (d i) (g i) (x i) y D := by
  have hp := e.toGate.pos
  have hv : 0 < 1-0*(σ*K)+z (σ*K) := by linarith only [s.nonneg (σ*K)]
  have hk : 1 < K^2 := one_lt_pow₀ (by linarith only [e.wide]) (by decide)
  have h₀ := (ew_small e.long.time (by norm_num : (-0.01:ℝ) < 0)).eventually_lt
    (e.speed_limit s) (div_pos hv (pow_pos e.long.scale 2))
  have h₁ := (ew_small e.long.time (by norm_num : (-0.78:ℝ) < 0)).const_mul 100
  rw [mul_zero] at h₁
  have h₂ := (e.seq.lim.quad.mono_left e.le).abs
  rw [abs_zero] at h₂
  have hc : 0 < ω^2/10 := by positivity
  filter_upwards [e.slide,e.mouth,e.coarse s hv,e.negligible,hj,hh,ht,h₀,
    h₁.eventually_lt_const one_pos,e.long.time.eventually (rem_le hp),
    e.factor_limit.eventually_const_lt hk,h₂.eventually_lt_const hc,
    e.offset_zero.eventually_lt_const hc]
    with i hi hm hg he hj' hh' hz h₀' h₁' hu hf ha ho
  have hn : Narrow (cfg p c σ i) (unit (p i) (c i)) (d i).T (d i).r (d i).w ω := by
    refine ⟨hi.flight,hp,hw,by rw [hi.height]; exact hm.upper,hj',?_,he⟩
    rw [cfg,coeff]
    simp only [abs_mul,abs_neg,Ew,show |σ| = 1 by
      rcases sq_eq_one_iff.mp hs with ha|ha <;> simp [ha],one_mul]
    exact hh'.trans_eq (by congr 1; ring)
  apply hi.evaluate hm hz hn h₀'.le h₁'.le hu hf.le _ ha.le ho.le
  rw [Ew,← Real.log_le_log_iff (neg_pos.mpr hi.neg) (Real.exp_pos _),Real.log_exp]
  unfold logD at hg
  linarith only [(abs_le.mp hg).2,hi.arc.duration]

theorem Estimate.raw_pos {q : Data} {u K ω x D : ℝ} {d : Shot} {g y : ℝ → ℝ}
    (e : Estimate q u K ω d g x y D) : 0 < raw u d :=
  div_pos (mul_pos (mul_pos (ρp _) e.sh.zero.pos) (Real.exp_pos _))
    (pow_pos e.sh.basic.pos _)

theorem Estimate.amplitude_pos {q : Data} {u K ω x D : ℝ} {d : Shot} {g y : ℝ → ℝ}
    (e : Estimate q u K ω d g x y D) : 0 < amplitude u d g x D :=
  div_pos (mul_pos e.dpos (neg_pos.mpr e.slope)) e.raw_pos

end DH5.Line.Lane
end
