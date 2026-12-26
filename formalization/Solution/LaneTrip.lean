module

public import Solution.LaneInput

/-! ### Families of long transfers from asymptotically constant heights -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

abbrev cfg (p : ℕ → Params) (c : ℕ → ℝ) (σ : ℝ) (i : ℕ) :=
  coeff (p i) (c i) σ
abbrev sectionPoint (p : ℕ → Params) (c : ℕ → ℝ) (σ : ℝ)
    (j : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (i : ℕ) :=
  gate (p i) (c i) σ (j i) (x i)
abbrev sloped (p : ℕ → Params) (c : ℕ → ℝ) (σ M : ℝ) (i : ℕ) :=
  slant M⁻¹ (σ*h (p i) (c i))

structure Gate (l : Ultrafilter ℕ) (j : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (ω : ℝ) : Prop where
  pos : 0 < ω
  small : ω ≤ tiny
  regular : ∀ᶠ i in l, ContDiffAt ℝ 3 (j i) (x i)
  level : Tendsto (fun i => j i (x i)) l (𝓝 ω)
  first : Tendsto (fun i => deriv (j i) (x i)) l (𝓝 0)
  second : Tendsto (fun i => dd (j i) (x i)) l (𝓝 0)

structure Trip (l : Ultrafilter ℕ) (p : ℕ → Params) (c : ℕ → ℝ) (Γ : ℕ → Orbit)
    (σ K ω : ℝ) (j : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (d : ℕ → Shot) (g : ℕ → ℝ → ℝ) : Prop
    extends Family l p c Γ σ K (sectionPoint p c σ j x) d, Gate l j x ω where
  slide : ∀ᶠ i in l, Slide (p i) (c i) σ K (Γ i) (j i) (x i) (d i) (g i)
  mouth : ∀ᶠ i in l, Mouth (cfg p c σ i) (j i) (x i) ω

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}

theorem Gate.fixed (hp : 0 < ω) (hs : ω ≤ tiny) : Gate l (fun _ _ => ω) x ω :=
  ⟨hp,hs,Eventually.of_forall (fun _ => contDiffAt_const),tendsto_const_nhds,
    by simp,by simp [dd]⟩

theorem Gate.slant (e : Along p Γ c) (hl : ↑l ≤ (atTop : Filter ℕ)) (hm : 1000000 ≤ M)
    (hr : Tendsto (width p c Γ σ M) l atTop) :
    Gate l (sloped p c σ M) (loc p c Γ σ M) M⁻¹ := by
  have hp : 0 < M := by linarith only [hm]
  have ha := inv_pos.mpr hp
  have hh := (e.lim.height.mono_left hl).const_mul σ
  rw [mul_zero] at hh
  have hv : Tendsto (fun i => v (loc p c Γ σ M i)) l (𝓝 0) := by
    apply hr.inv_tendsto_atTop.congr'
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    rw [loc,place,v,Real.exp_neg,Real.exp_log hi]; rfl
  have ht := (hh.const_mul M⁻¹).const_add 1
  refine ⟨ha,?_,Eventually.of_forall (fun _ =>
    ((slant_smooth _ _).of_le (by simp)).contDiffAt),?_,?_,?_⟩
  · rw [← one_div,div_le_iff₀ hp,tiny]; linarith only [hm]
  · simpa [sloped,Line.slant] using ((ht.mul hv).const_add M⁻¹).mul (hv.const_add 1)
  · simpa only [sloped,(slant_d _ _ _).deriv,slope,neg_zero,zero_mul] using
      hv.neg.mul ((ht.mul ((hv.const_mul 2).const_add 1)).const_add M⁻¹)
  have hd (a b : ℝ) : deriv (Line.slant a b) = Line.slope a b :=
    funext fun _ => (slant_d _ _ _).deriv
  simpa only [dd,sloped,hd,(slope_d _ _ _).deriv,accel,zero_mul] using
    hv.mul ((ht.mul ((hv.const_mul 4).const_add 1)).const_add M⁻¹)

theorem Family.trip (e : Family l p c Γ σ K (sectionPoint p c σ j x) d) (h : Gate l j x ω) :
    ∃ g, Trip l p c Γ σ K ω j x d g := by
  have hl : ∀ᶠ i in l, Launch (p i) (c i) σ K (Γ i) (j i) (x i) (d i) :=
    (e.passage.and h.regular).mono fun _ hi => ⟨hi.1,hi.2⟩
  have hm : ∀ᶠ i in l, Mouth (cfg p c σ i) (j i) (x i) ω := by
    have ha := h.first.abs
    have hb := h.second.abs
    have hu := e.long.start.pow 2
    rw [abs_zero] at ha hb
    rw [zero_pow (by decide : 2 ≠ 0)] at hu
    filter_upwards [hl,h.level.eventually_const_lt (half_lt_self h.pos),
      h.level.eventually_lt_const (by linarith only [h.pos] : ω < 2*ω),
      ha.eventually_lt_const h.pos,hb.eventually_lt_const h.pos,
      hu.eventually_lt_const (div_pos h.pos (by norm_num : (0:ℝ)<100))]
      with i hi hj hk hq hv he
    refine ⟨h.pos,h.small,hj.le,hk.le,hq.le,hv.le,?_⟩
    rw [← hi.first]
    have hh := hi.flight.strip _ (left_mem_Icc.mpr hi.arc.duration.le)
    exact (hh.basic.inhom le_rfl (hh.near.trans (by norm_num [tiny]))).1.trans he.le
  have ht : ∀ᶠ i in l, ∃ g, Slide (p i) (c i) σ K (Γ i) (j i) (x i) (d i) g := by
    filter_upwards [hl,hm,(e.seq.core (σ*K)).filter_mono e.le] with i hi hj hk
    apply hi.slide hk
    have hs := hi.flight.strip _ (left_mem_Icc.mpr hi.arc.duration.le)
    rw [hi.first,hi.height] at hs
    rw [input,hi.first]; exact hj.positive hs
  obtain ⟨g,hg⟩ := select_tail ht
  exact ⟨g,e,h,hg,hm⟩

end DH5.Line.Lane
end
