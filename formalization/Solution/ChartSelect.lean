module

public import Solution.ChartFamily

/-! ### Simultaneous choice of the two roots along a refining ultrafilter -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart
open Pre

theorem select_family {p : ℕ → Params} {C : ℕ → Orbit} {q : ℝ}
    (hp : normalized p) (h : ∀ n, marked (normalField (p n)) 0 (C n))
    (hq : Tendsto (fun n => (p n).a₁) atTop (𝓝 q))
    {l : Ultrafilter ℕ} (hl : ↑l ≤ (atTop : Filter ℕ)) :
    ∃ a c d x y, Family l p C q a c d x y := by
  have hex : ∀ n, ∃ C, marked (normalField (p n)) 0 C := fun n => ⟨_,h n⟩
  obtain ⟨K,_,hK⟩ := (projective_roots p hp hex).1
  obtain ⟨a,ha⟩ := finite_limit (l := l) (f := fun n => (p n).a₀) (Eventually.of_forall hK)
  obtain ⟨R,_,hR⟩ := hp.2.2
  have hδ : Tendsto (fun n => (p n).δ) atTop (𝓝 0) := by
    have hd := hp.small.2.2.2.mul hp.2.1
    rw [mul_zero] at hd
    exact hd.congr' (Eventually.of_forall fun i => div_mul_cancel₀ _ (hp.1 i).ne')
  have hb : ∃ b, Tendsto (fun i => (p i).δ/(p i).ε^2) l (𝓝 b) := by
    apply finite_limit (K := R)
    filter_upwards [hR.filter_mono hl] with i hi
    rw [abs_div,abs_of_pos (sq_pos_of_pos (hp.1 i)),div_le_iff₀ (sq_pos_of_pos (hp.1 i))]
    exact hi.2.2.2
  have hcoef : Coeff l p q a := ⟨Eventually.of_forall hp.1,hp.2.1.mono_left hl,ha,
    hq.mono_left hl,hp.small.2.2.1.mono_left hl,hδ.mono_left hl,hb⟩
  obtain ⟨D,hD,hg⟩ := good_tail hp hex
  have hm : Tendsto (fun n => margin (p n) (D n)) l (𝓝 0) := by
    apply Tendsto.mono_left _ hl
    simpa only [margin,abs_zero,mul_zero,add_zero] using
      ((hD.const_mul 2).add (hp.small.2.2.2.abs.const_mul 12)).add (hp.2.1.const_mul 3)
  obtain ⟨c,hc⟩ := select_tail ((hg.filter_mono hl).mono fun _ h' => h'.root_G)
  obtain ⟨d,hd⟩ := select_tail ((hg.filter_mono hl).mono fun _ h' => h'.root_H)
  obtain ⟨x,hx⟩ := finite_limit (hc.mono fun _ hi => hi.2.1)
  obtain ⟨y,hy⟩ := finite_limit (hd.mono fun _ hi => hi.2.1)
  have hc' := hc.mono fun _ hi => hi.1
  have hd' := hd.mono fun _ hi => hi.1
  have hs := (slack_tendsto hp h).mono_left hl
  have hx₁ := le_of_tendsto_of_tendsto hm.neg hx (hc.mono fun _ hi => hi.2.2.1.le)
  have hx₂ := le_of_tendsto_of_tendsto hx (hm.const_add 1) (hc.mono fun _ hi => hi.2.2.2.le)
  have hy₁ := le_of_tendsto_of_tendsto hm.neg hy.neg (hd.mono fun _ hi => hi.2.2.1.le)
  have hy₂ := le_of_tendsto_of_tendsto hy.neg (hm.const_add 1) (hd.mono fun _ hi => hi.2.2.2.le)
  have hye := tendsto_nhds_unique_of_eventuallyEq (hcoef.lim_H hy) tendsto_const_nhds hd'
  refine ⟨a,c,d,x,y,hcoef,hs,?_,hc',hd',hx,hy,
    ⟨by linarith only [hx₁],by linarith only [hx₂]⟩,
    ⟨by linarith only [hy₂],by linarith only [hy₁]⟩,
    tendsto_nhds_unique_of_eventuallyEq (hcoef.lim_G hx) tendsto_const_nhds hc',
    by linarith only [hye]⟩
  have hy' : |y| < 2 := by rw [abs_lt]; constructor <;> linarith only [hy₁,hy₂]
  filter_upwards [hd', hs.eventually_lt_const zero_lt_one,hy.abs.eventually_lt_const hy',
    (hcoef.lim_M hy).eventually_lt_const (by norm_num : (1:ℝ) < 2),
    (hcoef.lim_m hy).eventually_const_lt (by norm_num : 1/2 < (1:ℝ))] with i hi hi₁ hi₂ hi₃ hi₄
  exact regular_of_root (h i) hi₁.le hi hi₂.le hi₃.le hi₄.le

end DH5.Chart
end
