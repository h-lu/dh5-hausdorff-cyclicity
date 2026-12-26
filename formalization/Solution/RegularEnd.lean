module

public import Solution.RegularFar
public import Solution.BoundedRoof

/-! ### Uniform contraction for bounded launches and conclusion in the regular case -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Regular

open Lane

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c x : ℕ → ℝ} {l : Ultrafilter ℕ}
    {z k : ℝ → ℝ} {K M B : ℝ} {j f g u : ℕ → ℝ → ℝ} {d t : ℕ → Shot}

theorem constant_tilt {ω δ a b : ℝ} (hp : 0 < ω) (hd : ω ≤ δ)
    (ha : a < b) (hb : m b ≤ 1-40*δ) : Tilt (fun _ => ω) a ω := by
  have hv : θ b ≤ θ a := min_le_min le_rfl (Real.exp_le_exp.mpr (neg_le_neg ha.le))
  have ht : ω < θ a := by linarith only [trange b,hv,hb,hd,hp]
  have := θp a
  simp only [Tilt,dd,deriv_const',abs_zero]
  exact ⟨by linarith,by linarith,fun h => (ht.not_ge h).elim⟩

theorem near (s : Core.Series l p c Γ 0 1 0 z k) (hh : High p Γ)
    (hw : ∀ᶠ i in l, ¬ Good (p i) (c i) (Γ i))
    {R : ℝ} (hm : 1000000 ≤ M) (hr : Tendsto (width p c Γ 1 M) l (𝓝 R)) : False := by
  obtain ⟨δ,hδ,ports⟩ := Outward.ports_fixed s.seq s.le hm hr
  obtain ⟨N,S,hN,e,hd,hroom⟩ := ports (max (10^32) (2000000000000/δ))
  have hp : N⁻¹ ≤ cap :=
    (one_div_le_one_div_of_le (by norm_num) (le_of_max_le_left hN) |>.trans
      (by norm_num [cap] : 1/(10:ℝ)^32 ≤ cap)) |>.trans' (by rw [one_div])
  have hbig : 1000000000000*N⁻¹ ≤ δ/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ e.Mpos]
    linarith only [(div_le_iff₀ hδ).mp (le_of_max_le_right hN)]
  obtain ⟨x,hx,ha,B,hB,hu⟩ := Outward.constant_roof s e ⟨rfl,rfl,rfl⟩ hd hroom
  obtain ⟨u,hh'⟩ := select_tail hu
  obtain ⟨t,g,hg⟩ := near_trip hx e.α e.narrow (le_refl 1000000)
  obtain ⟨d,f,hf⟩ := make (u := u) s hh hw e.large (le_refl 1000000) hB hg
    (hh'.mono fun _ hi => hi.1) (ha.mono fun _ hi => hi.le)
    (hh'.mono fun _ hi => ⟨hi.2.1,hi.2.2.1.trans (by linarith only [hδ]),hi.2.2.2⟩)
  obtain ⟨y,Y,D,E,hc⟩ := hf.complete hp
    ((ha.and hroom).mono fun _ hi => constant_tilt e.α hd hi.1 hi.2)
  exact hc.impossible (hc.bounded_end hbig (hh'.mono fun _ hi => hi.2.2.1))

theorem good (s : Core.Series l p c Γ 0 1 0 z k) (hh : High p Γ) :
    GoodAlong l p c Γ := by
  by_contra h
  have hw : ∀ᶠ i in l, ¬ Good (p i) (c i) (Γ i) := Ultrafilter.eventually_not.mpr h
  have hm : (1000000:ℝ) ≤ 10^32 := by norm_num
  rcases width_cases s.seq s.le (by norm_num : (4:ℝ) ≤ 10^32) with ⟨R,hR⟩|hr
  · exact near s hh hw hm hR
  exact far s hh hw hm (by norm_num [cap]) hr

end DH5.Line.Regular
end
