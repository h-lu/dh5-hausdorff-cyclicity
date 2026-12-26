module

public import Solution.PolarIntegral

/-! ### Attraction for an interior limiting coefficient -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
namespace Chart
open Polar intervalIntegral

variable {p : Params} {C : Orbit} {α K w : ℝ}

theorem total {γ : ℝ → Point} {T : ℝ}
    (hm : IsMinimalPeriodParam (normalField p) C γ T)
    (hz : ∀ t, γ t ≠ 0) (hp : 0 < p.ε) (α w K : ℝ) :
    (∫ t in (0:ℝ)..T, control p α w K (γ t)) =
      (K-w/p.ε)*(∫ t in (0:ℝ)..T, ang 1 (γ t) ((normalField p).eval (γ t))) := by
  have hc := continuous_iff_continuousAt.mpr fun t => (hm.2.1 t).continuousAt
  let v := fun t => (normalField p).eval (γ t)
  have hf : Continuous v := vel_cont _ hc
  have ha : Continuous (fun t => K*ang 1 (γ t) (v t)) :=
    continuous_const.mul (cont_ang hc hf one_pos hz)
  have hb : Continuous (fun t => w*ang (p.ε^2) (γ t) (v t)) :=
    continuous_const.mul (cont_ang hc hf (sq_pos_of_pos hp) hz)
  have hr : Continuous (fun t => (3+α)*radial (p.ε^2) (γ t) (v t)) :=
    continuous_const.mul (cont_radial hc hf (sq_pos_of_pos hp) hz)
  have hs : Continuous (fun t => K*ang 1 (γ t) (v t) - w*ang (p.ε^2) (γ t) (v t)) := ha.sub hb
  dsimp only [control]
  unfold v at ha hb hr hs
  rw [integral_add (hr.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    integral_sub (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    integral_const_mul,integral_const_mul,integral_const_mul,
    radial_zero hm hz (sq_pos_of_pos hp),angle_change hm hz hp]
  field_simp
  ring

theorem multiplier_estimate (h : marked (normalField p) 0 C) (hp : 0 < p.ε)
    (he : Estimate p C α w K) (hw : K-w/p.ε ≤ 0) :
    0 < floquetMultiplier (normalField p) C ∧
      floquetMultiplier (normalField p) C ≤ Real.exp (K-w/p.ε) := by
  obtain ⟨r,_,hr⟩ := ray_hit h.2 (v := (0,1)) (by simp)
  obtain ⟨γ,T,hγ,hm⟩ := exists_isMinimalPeriodParam h.1 _ hr
  have hmem (t) : γ t ∈ C := by rw [hm.2.2.2.1]; exact mem_range_self t
  have hz (t) : γ t ≠ 0 := fun e => h.2.1 (e ▸ hmem t)
  have ha (t) := marked_rotation_zero h (zero p) (by exact one_pos) (Or.inl (hmem t)) (hz t)
  have h₀ : (γ 0).1 = 0 := by simp [hγ]
  obtain ⟨s,_,hs⟩ := ray_hit h.2 (v := (1,0)) (by simp)
  have hl := angular_lower hm ha h₀ ⟨_,hs,by simp⟩
  have hc := continuous_iff_continuousAt.mpr fun t => (hm.2.1 t).continuousAt
  have hd : Continuous (fun t => (normalField p).div (γ t)) := by unfold QuadField.div; fun_prop
  rw [floquetMultiplier_eq_exp_integral_div hm]
  refine ⟨Real.exp_pos _,Real.exp_le_exp.mpr ?_⟩
  refine (integral_mono_on hm.1.le (hd.intervalIntegrable _ _)
    ((cont_control hc hz hp α w K).intervalIntegrable _ _)
    (fun t _ => div_estimate h hp he (hmem t))).trans ?_
  rw [total hm hz hp]
  simpa only [mul_one] using mul_le_mul_of_nonpos_left hl hw

end Chart
open Chart

theorem interior_attraction : InteriorAttraction := by
  intro p C q hp h hq hq'
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  obtain ⟨a,c,d,x,y,hf⟩ := select_family hp h hq hl
  obtain ⟨α,w,K,hw,he⟩ := estimate hf hq'
  have heps : Tendsto (fun i => (p i).ε) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.eps,hf.pos⟩
  have ht : Tendsto (fun i => K-w/(p i).ε) l atBot := by
    have hb := (tendsto_inv_nhdsGT_zero.comp heps).const_mul_atTop hw
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [hb.eventually (eventually_ge_atTop (K-b))] with i hi
    rw [div_eq_mul_inv]
    exact sub_le_comm.mp hi
  have hr := (he.and (ht.eventually (eventually_le_atBot 0))).mono fun i hi =>
    multiplier_estimate (h i) (hp.1 i) hi.1 hi.2
  exact squeeze_zero' (hr.mono fun _ hi => hi.1.le) (hr.mono fun _ hi => hi.2)
    (Real.tendsto_exp_atBot.comp ht)

end DH5
end
