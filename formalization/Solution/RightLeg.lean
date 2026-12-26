module

public import Solution.RightTransfer

/-! ### Derivative limits for the map from the right cut to the lower passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Finite

open Chart Scalar

theorem slope_smooth {b : ℝ} (hb : b ≠ 0) : C2 slope b := by unfold C2 slope; fun_prop
theorem slope_d {b : ℝ} (hb : b ≠ 0) : deriv slope b = 1/b^2 := by
  simpa only [neg_div,neg_neg] using! ((hasDerivAt_id' b).inv hb).neg.deriv

theorem slope_bend {b : ℝ} (hb : b ≠ 0) : bend slope b = -2/b := by
  have hh : deriv slope =ᶠ[𝓝 b] fun s => 1/s^2 :=
    (eventually_ne_nhds hb).mono fun _ hs => slope_d hs
  have hd : HasDerivAt (fun s : ℝ => 1/s^2) ((0*b^2-1*(2*b))/((b^2)^2)) b := by
    convert! (hasDerivAt_const b (1:ℝ)).fun_div ((hasDerivAt_id' b).pow 2)
      (pow_ne_zero _ hb) using 1
    simp
  rw [bend,dd,hh.deriv_eq,hd.deriv,slope_d hb]; field_simp; ring

theorem start_eq {a b : ℝ} (hb : b ≠ 0) :
    Upper.start a b = point (slope b) (ray a (slope b)) := by
  ext <;> dsimp [Upper.start,Upper.point,point,ray,slope] <;> field_simp

structure Leg (p : Params) (C : Orbit) (b : ℝ) (z : ℝ → ℝ) : Prop where
  output : Output p C b z
  route : Route ((-1:ℝ) • normalField p) (Upper.start (level C b)) (point (-64)) b (z ∘ slope)
  arrives : (z ∘ slope) b = U C (-64)

theorem leg {p : Params} {C : Orbit} {b : ℝ} {z : ℝ → ℝ} (hb : b ≠ 0)
    (hz : Output p C b z) : Leg p C b z := by
  unfold Output at hz
  have hc := slope_smooth hb
  exact ⟨hz,hz.route.reparam hc rfl (hz.route.1.comp b hc)
    ((eventually_ne_nhds hb).mono fun _ hi => start_eq hi) (Eventually.of_forall fun _ => rfl),
    hz.endpoint⟩

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ}

theorem Right.legs (h : Right p C b) : ∃ z : ℕ → ℝ → ℝ,
    (∀ᶠ i in atTop, Leg (p i) (C i) (b i) (z i)) ∧
    Tendsto (fun i => deriv (z i ∘ slope) (b i)) atTop (𝓝 (Real.exp 65)) ∧
    Tendsto (fun i => bend (z i ∘ slope) (b i)) atTop (𝓝 4) := by
  obtain ⟨z,hz⟩ := h.outputs
  unfold Output at hz
  have hn := h.limit.eventually_ne (by norm_num : (-1:ℝ) ≠ 0)
  refine ⟨z,(hn.and hz).mono fun _ hi => leg hi.1 hi.2,?_⟩
  obtain ⟨hg,hh,hj⟩ := jet_limits (w := U ∘ C) h.slope_lim (tendsto_const_nhds (x := (-64:ℝ)))
    (Eventually.of_forall fun i => graph_U (h.seq.orbit i)) (fun _ he => h.jets he)
  obtain ⟨h₁,h₂⟩ := h.signal
  have hd : Tendsto (fun i => deriv (z i) (slope (b i))) atTop (𝓝 (Real.exp 65)) := by
    have hk := h₁.mul hg
    norm_num at hk
    exact hk.congr' (hz.mono fun _ hi => hi.first.symm)
  have he : Tendsto (fun i => bend (z i) (slope (b i))) atTop (𝓝 2) := by
    have hk := ((h₂.div h₁ one_ne_zero).sub hj).add (h₁.mul hh)
    norm_num at hk
    exact hk.congr' (hz.mono fun _ hi => hi.second.symm)
  have hs : Tendsto (fun i => deriv slope (b i)) atTop (𝓝 1) := by
    have hk := (tendsto_const_nhds (x := (1:ℝ))).div (h.limit.pow 2) (by norm_num)
    norm_num at hk
    exact hk.congr' (hn.mono fun _ hi => (slope_d hi).symm)
  have ht : Tendsto (fun i => bend slope (b i)) atTop (𝓝 2) := by
    have hk := (tendsto_const_nhds (x := (-2:ℝ))).div h.limit (by norm_num)
    norm_num at hk
    exact hk.congr' (hn.mono fun _ hi => (slope_bend hi).symm)
  constructor
  · have hk := hd.mul hs
    rw [mul_one] at hk
    exact hk.congr' ((hz.and hn).mono fun _ hi => (d_comp hi.1.route.1 (slope_smooth hi.2)).symm)
  have hk := (he.mul hs).add ht
  norm_num at hk
  apply hk.congr'
  filter_upwards [hz,hn,hd.eventually_ne (Real.exp_pos _).ne',hs.eventually_ne one_ne_zero]
    with i hi ha h₃ h₄
  exact (bend_comp hi.route.1 (slope_smooth ha) h₃ h₄).symm

end DH5.Finite
end
