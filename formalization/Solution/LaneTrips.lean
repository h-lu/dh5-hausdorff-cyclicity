module

public import Solution.LaneTrip

/-! ### Choosing the side maps for each of the three launch geometries -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} {K M σ ω : ℝ} {j g : ℕ → ℝ → ℝ} {d : ℕ → Shot}

theorem Family.move {z : ℕ → Point} (e : Family l p c Γ σ K z d)
    (h : Gate l j x ω) (hz : ∀ᶠ i in l, sectionPoint p c σ j x i = z i) :
    ∃ g, Trip l p c Γ σ K ω j x d g := by
  refine Family.trip ⟨e.seq,e.le,e.wide,?_,?_⟩ h
  · filter_upwards [e.passage,hz] with i hi hj
    rwa [hj]
  exact e.far.congr' (hz.mono fun _ hi => by rw [← hi])

theorem left_trip (e : Along p Γ c) (hl : ↑l ≤ (atTop : Filter ℕ))
    (hm : 1000000 ≤ M) (hk : 1000000 ≤ K) :
    ∃ d g, Trip l p c Γ (-1) K M⁻¹ (sloped p c (-1) M) (loc p c Γ (-1) M) d g := by
  obtain ⟨d,hd⟩ := e.left hm hk
  have hh : Family l p c Γ (-1) K (fun i => edge (p i) (c i) (Γ i) M) d :=
    ⟨e,hl,hk,hd.passage.filter_mono hl,hd.far.mono_left hl⟩
  have hr := (e.enormous (by linarith only [hm] : 4 ≤ M)).mono_left hl
  refine ⟨d,hh.move (Gate.slant e hl hm hr) ?_⟩
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  simpa only [neg_neg,one_mul] using! place_eq (by norm_num : (-1:ℝ)^2=1)
    (by linarith only [hm] : 0 < M) hi

theorem far_trip (e : Along p Γ c) (hl : ↑l ≤ (atTop : Filter ℕ))
    (hm : 1000000 ≤ M) (hk : 1000000 ≤ K) (hr : Tendsto (width p c Γ 1 M) l atTop) :
    ∃ d g, Trip l p c Γ 1 K M⁻¹ (sloped p c 1 M) (loc p c Γ 1 M) d g := by
  obtain ⟨d,hd⟩ := (e.right_far hl hm hr).right hk
  refine ⟨d,hd.move (Gate.slant e hl hm hr) ?_⟩
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
  simpa only [neg_one_mul] using! place_eq (by norm_num : (1:ℝ)^2=1)
    (by linarith only [hm] : 0 < M) hi

theorem near_trip (e : Ready l p c Γ (fun i => Outward.base (p i) (c i) ω (x i)))
    (hp : 0 < ω) (hs : ω ≤ tiny) (hk : 1000000 ≤ K) :
    ∃ d g, Trip l p c Γ 1 K ω (fun _ _ => ω) x d g := by
  obtain ⟨d,hd⟩ := e.right hk
  exact ⟨d,hd.trip (Gate.fixed hp hs)⟩

namespace Trip
variable (e : Trip l p c Γ σ K ω j x d g)
include e

theorem speed_limit (s : Core.Series l p c Γ b a H z k) :
    Tendsto (fun i => speed (cfg p c σ i) (d i)) l (𝓝 ((a-b*(σ*K)+z (σ*K))/K^2)) :=
  ((s.speed_at _).div_const _).congr' ((e.slide.and (s.core (σ*K))).mono
    fun _ hi => (hi.1.vel hi.2).symm)

theorem factor_limit :
    Tendsto (fun i => factor (unit (p i) (c i)) (d i)) l (𝓝 (K^2)) := by
  have ht := (e.seq.shrink.mono_left e.le).const_mul K
  rw [mul_zero] at ht
  have hh := tendsto_const_nhds (x := K^2) |>.div (ht.const_add 1) (by norm_num)
  rw [add_zero,div_one] at hh
  exact hh.congr' (e.slide.mono fun _ hi => hi.factor_eq.symm)

theorem input_bounds : ∀ᶠ i in l, ω/4 ≤ input (cfg p c σ i) (j i) (d i) ∧
    input (cfg p c σ i) (j i) (d i) ≤ 3*ω ∧ |turn (cfg p c σ i) (j i) (d i)| ≤ 100 := by
  filter_upwards [e.slide,e.mouth] with i hi hj
  have hs := hi.flight.strip _ (left_mem_Icc.mpr hi.arc.duration.le)
  rw [hi.first,hi.height] at hs
  unfold input turn
  rw [hi.first,input,hi.first]
  exact ⟨(hj.cross hs).1,(hj.cross hs).2,hj.turn hs (hi.regular.of_le (by norm_num))⟩

end Trip

end DH5.Line.Lane
end
