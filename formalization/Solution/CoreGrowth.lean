module

public import Solution.CoreShape

/-! ### The zero branch and quantitative bounds for an outgoing branch -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core.Shape

variable {b a H : ℝ} {z k : ℝ → ℝ} (e : Shape b a H z k)
include e

theorem zero {t : ℝ} (hh : H = 0) (hp : 0 < a-b*t) : z t = 0 := by
  let δ := (a-b*t)/(2*(|t|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hm : (|t|+1)*δ*2 = a-b*t := by unfold δ; field_simp
  have ha (n : ℕ) : ∀ r : ℝ, r ≤ t → r ≤ -1000000+n*δ → z r = 0 := by
    induction n with
    | zero => exact fun _ _ hr => e.left hh (by simpa using hr)
    | succ n ih =>
      intro r hr hr'
      have hb := e.tangent r (r-δ)
      rw [ih (r-δ) (by linarith only [hr,hd]) (by push_cast at hr'; linarith only [hr'])] at hb
      have hz : z r ≤ k r*δ := by linarith only [hb]
      have hk := nonneg_of_mul_nonneg_left ((e.nonneg r).trans hz) hd
      have hv : a-b*t ≤ a-b*r+z r := by
        linarith only [mul_le_mul_of_nonneg_left hr e.bpos,e.nonneg r]
      have hc : k r*(a-b*t) ≤ t*z r := by
        linarith only [mul_le_mul_of_nonneg_left hv hk,mul_le_mul_of_nonneg_right hr
          (e.nonneg r),show k r*(a-b*r+z r) = r*z r by simpa [hh] using e.identity r]
      apply le_antisymm _ (e.nonneg r)
      apply nonpos_of_mul_nonpos_left _ (show 0 < |t|+2 by positivity)
      rw [← hm] at hc
      linarith only [hc,hz,mul_le_mul_of_nonneg_left hz (abs_nonneg t),
        mul_le_mul_of_nonneg_right (le_abs_self t) (e.nonneg r)]
  obtain ⟨n,hn⟩ := exists_nat_gt ((t+1000000)/δ)
  exact ha n t le_rfl (by linarith only [(div_lt_iff₀ hd).mp hn])

theorem straight (h : Regular b a H) (t : ℝ) : z t = 0 :=
  e.zero h.2.2 (by simp [h.1,h.2.1])

theorem grow (h : ¬ Regular b a H) : Tendsto z atTop atTop := by
  by_cases hb : 0 < b
  · apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop ((r+a)/b)] with t ht
    linarith only [(div_le_iff₀ hb).mp ht,e.drift t]
  have hb' := le_antisymm (le_of_not_gt hb) e.bpos
  have hh : 0 < H := e.hpos.lt_of_ne fun h₀ => h (e.regular hb' h₀.symm)
  have hk : 0 < k 1 := pos_of_mul_pos_left
    (show 0 < k 1*(a-b*1+z 1) by rw [e.identity]; simpa using add_pos_of_nonneg_of_pos (e.nonneg 1) hh) (e.drift 1)
  apply tendsto_atTop.2
  intro r
  filter_upwards [eventually_ge_atTop (r/k 1+1)] with t ht
  have he : r/k 1 ≤ t-1 := by linarith only [ht]
  linarith only [(div_le_iff₀ hk).mp he,e.tangent 1 t,e.nonneg 1]

theorem quadratic (h : ¬ Regular b a H) :
    ∀ᶠ t in atTop, t^2/8 ≤ z t ∧ z t ≤ 2*t^2 ∧ 0 < a-b*t+z t := by
  have hg := e.grow h
  have h₀ := e.bound
  have hv (t : ℝ) (ht : 0 < t) (hz : 1 ≤ z t) : 0 < a-b*t+z t := by
    have hp : 0 < t*z t+H :=
      add_pos_of_pos_of_nonneg (mul_pos ht (zero_lt_one.trans_le hz)) e.hpos
    rw [← e.identity] at hp
    exact (e.drift t).lt_of_ne (fun he => by rw [← he,mul_zero] at hp; exact lt_irrefl _ hp)
  have hl : ∀ᶠ t in atTop, t^2/8 ≤ z t := by
    filter_upwards [eventually_gt_atTop 0,
      (hg.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).eventually
        (eventually_ge_atTop 1)] with t ht hh
    have hz : 1 ≤ z (t/2) := hh
    have hu := hv _ (half_pos ht) hz
    have hk : t/4 ≤ k (t/2) := by
      apply le_of_mul_le_mul_right _ hu
      rw [e.identity]
      linarith only [mul_le_mul_of_nonneg_left ((abs_le.mp h₀.2.1).2.trans hz) ht.le,
        mul_nonneg e.bpos (sq_nonneg t),e.hpos]
    linarith only [mul_le_mul_of_nonneg_right hk ht.le,e.tangent (t/2) t,hz]
  filter_upwards [hl,eventually_ge_atTop 100,
    (tendsto_pow_atTop (show 2 ≠ (0:ℕ) by norm_num)).eventually (eventually_ge_atTop (10*z 0))]
    with t hh ht hh'
  have he : 10*z 0 ≤ t^2 := hh'
  have hp : 0 < t := by linarith only [ht]
  have ht' : 100*t ≤ t^2 := by nlinarith only [ht]
  have hz : 1 ≤ z t := by linarith only [hh,ht',ht]
  have hu := hv t hp hz
  have hk : k t ≤ 3*t/2 := by
    apply le_of_mul_le_mul_right _ hu
    rw [e.identity]
    have h₁ : 3*t+4 ≤ z t := by linarith only [hh,ht',ht]
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,ht,h₀.2.2,
      mul_le_mul_of_nonneg_right h₀.1 (sq_nonneg t),
      mul_le_mul_of_nonneg_right (abs_le.mp h₀.2.1).1 hp.le]
  exact ⟨hh,by linarith only [mul_le_mul_of_nonneg_right hk hp.le,e.tangent t 0,he,sq_nonneg t],hu⟩

end DH5.Line.Core.Shape
end
