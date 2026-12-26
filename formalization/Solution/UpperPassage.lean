module

public import Solution.UpperFamily

/-! ### Projected starting coordinate and the passage map to the negative slope section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

namespace Track

structure Shot where
  x : ℝ → ℝ
  y : ℝ → ℝ
  τ : ℝ → ℝ
  deriving Inhabited

def Shot.map (d : Shot) (a s : ℝ) := Real.log a - d.τ s
def Shot.pos (d : Shot) := d.y 0

theorem Shot.jet (d : Shot) (a : ℝ) {s : ℝ} (h : C2 d.τ s) :
    C2 (d.map a) s ∧ deriv (d.map a) s = -deriv d.τ s ∧ dd (d.map a) s = -dd d.τ s := by
  have he : deriv (d.map a) =ᶠ[𝓝 s] fun z => -deriv d.τ z :=
    (h.eventually (by simp)).mono fun _ hz => ((C2.d hz).const_sub _).deriv
  exact ⟨contDiffAt_const.sub h,he.eq_of_nhds,he.deriv_eq.trans h.dd.neg.deriv⟩

end Track

namespace Upper
open Track

structure Passage (p : Params) (C : Orbit) (b : ℝ) (d : Shot) : Prop where
  arc : Arc p C b d.x
  transit : Transit d.x (B p) (deriv (B p)) (T C b) (error C b) d.y d.τ
  route : Route (normalField p) (start (W C b)) finish b (d.map (W C b))
  endpoint : d.map (W C b) b = Real.log (Chart.V C (-1))

variable {p : Params} {C : Orbit} {b : ℝ} {x : ℝ → ℝ} {d : Shot}

theorem passage (h : marked (normalField p) 0 C) (hb : b < 0) (hx : Arc p C b x)
    (hc : Control (A p (W C b)) (B p) x (T C b) (error C b)) (hs : error C b ≤ 1/2097152) :
    ∃ d, Passage p C b d := by
  have hw := pos h.2 b
  have he : x (T C b) = 1 := hx.terminal
  have hd : 1/2 ≤ |x (T C b)-x 0| := by
    rw [he,hx.initial]
    exact le_trans (by linarith only [hb]) (le_abs_self _)
  have ht : 0 < T C b := hx.duration
  have hp (t) (hi : t ∈ Icc 0 (T C b)) : (t,x t) ∈ domain p (W C b) ∧
      0 < σ p (W C b) t (x t) ∧ HasDerivAt x (A p (W C b) t (x t)) t :=
    ⟨(hx.coord _ hi).2.1,div_pos (height_pos hw _) (hx.coord _ hi).2.1,(hx.coord _ hi).2.2.2⟩
  obtain ⟨y,τ,hy,hr⟩ := hc.result (frame p hw) (regular _ _) ht (Real.sqrt_pos.mpr hw) hs hd hp
    (hx.coord _ (right_mem_Icc.mpr ht.le)).2.2.1.ne'
  let d : Shot := ⟨x,y,τ⟩
  refine ⟨d,hx,hy,?_,?_⟩
  · apply hr.reparam (g := id) contDiffAt_id hx.initial.symm
    · exact (d.jet _ (hx.initial ▸ hy.smooth)).1
    · exact Eventually.of_forall fun z => by simp [start,Z,height]
    exact Eventually.of_forall fun z => by rw [he]; exact (physical hw _).symm
  change Real.log (W C b) - τ b = _
  have hf := hy.end_eq
  rw [hx.initial] at hf
  rw [hf,T,time,one h]; ring

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ} {d : ℕ → Shot}

theorem passages (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1))) :
    ∃ d : ℕ → Shot, ∀ᶠ i in atTop, Passage (p i) (C i) (b i) (d i) := by
  obtain ⟨x,hx⟩ := select_tail (arcs h hb)
  apply select_tail
  filter_upwards [control h hb hx,hx,hb.eventually_lt_const (by norm_num : (-1:ℝ) < 0),
    (err_limit h hb).eventually_lt_const (by norm_num : (0:ℝ) < 1/2097152)]
    with i hc hi hj hk
  exact passage (h.orbit i) hj hi hc hk.le

theorem pos_limit (h : Sequence p C 0) (hb : Tendsto b atTop (𝓝 (-1)))
    (hd : ∀ᶠ i in atTop, Passage (p i) (C i) (b i) (d i)) :
    Tendsto (fun i => (d i).pos) atTop (𝓝 (-1)) := by
  have hs : Tendsto (fun i => (d i).pos-b i) atTop (𝓝 0) := by
    apply abs_bound_zero (by simpa using! (err_limit h hb).const_mul (16:ℝ) :
      Tendsto (fun i => 16*error (C i) (b i)) atTop (𝓝 0))
    filter_upwards [hd] with i hi
    have ht := hi.transit.near 0 (left_mem_Icc.mpr hi.transit.time.le)
    simpa [Track.decay,hi.arc.initial,Shot.pos] using ht
  simpa using! hs.add hb

end Upper

end DH5
end
