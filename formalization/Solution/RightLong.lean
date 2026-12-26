module

public import Solution.RightSize

/-! ### A second long flight forces the regular central coefficients -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Core

variable {l : Ultrafilter ℕ} {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ}

def across (p : Params) (c : ℝ) (Γ : Orbit) (M : ℝ) :=
  edge p c Γ (-M)

structure Ready (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (z : ℕ → Point) : Prop where
  seq : Along p Γ c
  le : ↑l ≤ (atTop : Filter ℕ)
  hit : ∀ᶠ i in l, z i ∈ Γ i
  pos : ∀ᶠ i in l, 0 < x (p i) (c i) (z i)
  small : ∀ᶠ i in l, Lane.scaled (p i) (c i) 1 (z i) ≤ 2*Lane.tiny
  far : Tendsto (fun i => unit (p i) (c i)/x (p i) (c i) (z i)) l (𝓝 0)

namespace Ready
variable {z : ℕ → Point} (e : Ready l p c Γ z)
include e

theorem right {K : ℝ} (hk : 1000000 ≤ K) :
    ∃ q, Lane.Family l p c Γ 1 K z q := by
  have ht := e.far.const_mul K
  rw [mul_zero] at ht
  have hx : ∀ᶠ i in l, ∃ q, Lane.Passage (p i) (c i) 1 K (Γ i) (z i) q := by
    filter_upwards [e.seq.scales.filter_mono e.le,e.hit,e.pos,e.small,ht.eventually_lt_const one_pos,
      (e.seq.lim.quad.abs.eventually_lt_const (by norm_num [Lane.tiny] :
        |(0:ℝ)| < Lane.tiny)).filter_mono e.le] with i hi hh hp hs hf hq
    rw [← mul_div_assoc,div_lt_iff₀ hp] at hf
    exact Lane.arrive (by norm_num) hk (e.seq.seq.orbit i) hi hq.le hh hf hs
  obtain ⟨q,hq⟩ := select_tail hx
  exact ⟨q,e.seq,e.le,hk,hq,by simpa only [one_mul] using e.far⟩

theorem regular {b a H : ℝ} {Z k : ℝ → ℝ} (s : Series l p c Γ b a H Z k) :
    Core.Regular b a H := by
  obtain ⟨_,hh⟩ := e.right (le_refl 1000000)
  have hc : 0 ≤ -H := by
    apply hh.long.sign_limit
    simpa [cfg,data,Lane.coeff,neg_div] using s.lH.neg
  have hH := le_antisymm (neg_nonneg.mp hc) s.forcing
  apply s.shape.regular _ hH
  by_contra! he
  have hb := s.inbound.lt_of_ne (Ne.symm he)
  let K := max 1000000 (4/b)
  obtain ⟨_,hr⟩ := e.right (show 1000000 ≤ K from le_max_left _ _)
  have ht := hr.bound one_pos
  simp only [one_mul] at ht
  have hl := (((s.lH.abs.const_mul 2).div_const K).const_add 1)
  rw [hH,abs_zero,mul_zero,zero_div,add_zero] at hl
  have hz := le_of_tendsto_of_tendsto (s.lz K) hl ht
  have hk : 4/b ≤ K := le_max_right _ _
  linarith only [s.drift K,hz,(abs_le.mp s.shape.bound.2.1).2,(div_le_iff₀ hb).mp hk]

end Ready

namespace Along
variable (e : Along p Γ c) {M : ℝ}
include e
theorem right_far (hl : ↑l ≤ (atTop : Filter ℕ)) (hm : 1000000 ≤ M)
    (hr : Tendsto (fun i => size (p i) (c i) (Γ i) 1 M) l atTop) :
    Ready l p c Γ (fun i => across (p i) (c i) (Γ i) M) := by
  have hM : 0 < M := by linarith only [hm]
  have hx : Tendsto (fun i => x (p i) (c i) (across (p i) (c i) (Γ i) M)) l atTop := by
    apply hr.congr'
    filter_upwards [e.simple.filter_mono hl] with i hi
    rw [size_eq hi (by norm_num : (1:ℝ)^2 = 1),neg_one_mul,one_mul]
    rfl
  refine ⟨e,hl,(e.simple.filter_mono hl).mono fun _ h => Sky.hit h (e.seq.orbit _) _,
    hx.eventually (eventually_gt_atTop 0),?_,(e.shrink.mono_left hl).div_atTop hx⟩
  have hh := e.lim.height.mono_left hl
  have hv := (hr.inv_tendsto_atTop)
  have ht := ((hv.mul ((hh.const_mul M⁻¹).const_add 1)).const_add M⁻¹).mul (hv.const_add 1)
  rw [mul_zero,add_zero,zero_mul,add_zero,mul_one] at ht
  have hu : M⁻¹ < 2*Lane.tiny := by
    rw [← one_div,div_lt_iff₀ hM,Lane.tiny]
    linarith only [hm]
  filter_upwards [e.simple.filter_mono hl,hr.eventually (eventually_gt_atTop 0),
    ht.eventually_lt_const hu] with i hi hp ha
  have hz := place_eq (by norm_num : (1:ℝ)^2=1) hM hp
  rw [neg_one_mul] at hz
  rw [across,← hz,cut,Lane.scaled,Lane.logX,(Lane.coordinates hi _ _ _).1,
    one_mul,one_mul,one_mul,Real.log_exp,(Lane.coordinates hi _ _ _).2,
    mul_div_cancel_left₀ _ (Lane.ρp _).ne',slant,place,Lane.v,Real.exp_neg,Real.exp_log hp,
    mul_comm (1+_)]
  exact ha.le

end Along

end DH5.Line
end
