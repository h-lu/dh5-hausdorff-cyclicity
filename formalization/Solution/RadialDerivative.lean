module

public import Solution.RadialProfile

/-! ### Differentiating reciprocal radii by squeezing between two supports -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {m v n u : Point} {R : Point → ℝ} {C : Orbit}

theorem det_cont : Continuous (fun x : Point × Point => det2 x.1 x.2) := by
  unfold det2; fun_prop

namespace Profile

def vel (X : QuadField) (m : Point) (R : Point → ℝ) (v : Point) := liftedField X m v (R v)
def ang (X : QuadField) (m : Point) (R : Point → ℝ) (v : Point) := det2 v (vel X m R v)
def N (X : QuadField) (m : Point) (R : Point → ℝ) (v u : Point) :=
  R v*det2 u (vel X m R v) / ang X m R v

variable (h : Profile X m R)
include h

theorem vel_cont : Continuous (vel X m R) :=
  lifted_cont.comp (continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk h.cont)))
theorem ang_cont : Continuous (ang X m R) :=
  det_cont.comp (continuous_id.prodMk h.vel_cont)

theorem differential (ha : ang X m R v ≠ 0) :
    ∃ n, form n v = R v ∧ (∀ u, form n u ≤ R u) ∧ ∀ u, N X m R v u = form n u := by
  obtain ⟨n,hn,hb,hc⟩ := h.support v
  refine ⟨n,hn,hb,fun u => ?_⟩
  rw [N,div_eq_iff ha,← hn,ang]
  change form n (vel X m R v) = 0 at hc
  unfold form det2 at *
  linear_combination -(v.1*u.2-v.2*u.1)*hc

theorem derivative {γ : ℝ → Point} {t : ℝ} (hd : HasDerivAt γ u t)
    (hn : ang X m R (γ t) ≠ 0) :
    HasDerivAt (fun s => R (γ s)) (N X m R (γ t) u) t := by
  let F := fun s => R (γ s)
  let a := fun s => N X m R (γ t) (slope γ t s)
  let b := fun s => N X m R (γ s) (slope γ t s)
  have hh {f : ℝ → Point} (hf : Tendsto f (𝓝[≠] t) (𝓝 (γ t))) :
      Tendsto (fun s => N X m R (f s) (slope γ t s)) (𝓝[≠] t) (𝓝 (N X m R (γ t) u)) :=
    (((h.cont.tendsto _).comp hf).mul ((det_cont.tendsto _).comp
      (hd.tendsto_slope.prodMk_nhds ((h.vel_cont.tendsto _).comp hf)))).div
        ((h.ang_cont.tendsto _).comp hf) hn
  have ha : Tendsto a (𝓝[≠] t) (𝓝 (N X m R (γ t) u)) := hh tendsto_const_nhds
  have hγ : Tendsto γ (𝓝[≠] t) (𝓝 (γ t)) := hd.continuousAt.continuousWithinAt
  have hb : Tendsto b (𝓝[≠] t) (𝓝 (N X m R (γ t) u)) := hh hγ
  have he : ∀ᶠ s in 𝓝[≠] t,
      min (a s) (b s) ≤ slope F t s ∧ slope F t s ≤ max (a s) (b s) := by
    filter_upwards [((h.ang_cont.tendsto _).comp hγ).eventually_ne hn,
      self_mem_nhdsWithin] with s hs ht
    obtain ⟨l,hl,h₁,hh⟩ := h.differential hn
    obtain ⟨r,hr,h₂,hk⟩ := h.differential hs
    dsimp only [a,b]
    rw [hh,hk,slope_def_module γ,slope_def_field,form_smul,form_smul,
      form_sub,form_sub,hl,hr,← div_eq_inv_mul,← div_eq_inv_mul]
    have he := sub_le_sub_left (h₂ (γ t)) (R (γ s))
    have hg := sub_le_sub_right (h₁ (γ s)) (R (γ t))
    rcases le_total t s with ht|ht
    · exact ⟨min_le_of_left_le (div_le_div_of_nonneg_right hg (sub_nonneg.mpr ht)),
        le_max_of_le_right (div_le_div_of_nonneg_right he (sub_nonneg.mpr ht))⟩
    exact ⟨min_le_of_right_le (div_le_div_of_nonpos_of_le (sub_nonpos.mpr ht) he),
      le_max_of_le_left (div_le_div_of_nonpos_of_le (sub_nonpos.mpr ht) hg)⟩
  rw [hasDerivAt_iff_tendsto_slope]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ha.min hb)
    (by simpa using ha.max hb) (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
end Profile

end DH5
end
