module

public import Solution.OuterSignal

/-! ### Two uniform derivative limits for the outgoing section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Infinity

open Chart Scalar

def pulse (p : Params) (C : Orbit) (u : Cuts) := signal p (V C u.s)
def A₁ (p : Params) (C : Orbit) (x : ℝ) := Fu p x (left C x)
def A₂ (p : Params) (C : Orbit) (x : ℝ) := Fuu p x (left C x)
def D₂ (p : Params) (C : Orbit) (u : Cuts) := distortion (A₁ p C) (A₂ p C) u.s 64

namespace Series

variable {p : ℕ → Params} {C : ℕ → Orbit} {u : ℕ → Cuts} (h : Series p C u)
include h

theorem pulse_lim :
    Tendsto (fun i => pulse (p i) (C i) (u i) (u i).s / (u i).s) atTop (𝓝 1) ∧
    Tendsto (fun i => deriv (pulse (p i) (C i) (u i)) (u i).s) atTop (𝓝 1) := by
  apply (Prod.tendsto_iff (fun i => (pulse (p i) (C i) (u i) (u i).s / (u i).s,
    deriv (pulse (p i) (C i) (u i)) (u i).s)) (1,1)).mp
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  have hj := h.joined.filter_mono hl
  obtain ⟨r,hr⟩ := finite_limit (f := fun i => (u i).s) (K := 2)
    (hj.mono fun _ hi => by rw [abs_of_pos hi.outlet.s_pos]; exact hi.outlet.upper)
  have hw : Tendsto (fun i => (u i).w) l (𝓝 0) := h.small.mono_left hl
  have he := (h.data.bad.norm.2.1.mono_left hl).pow 2
  have hd := (h.data.bad.limit (Or.inl rfl)).2.2.mono_left hl
  have hg := (hw.pow 5).const_mul 3
  have hg' := (hw.pow 5).const_mul 4
  norm_num at hg hg' he
  have h₁ := abs_bound_zero hg (hj.mono fun _ hi => hi.outlet.outer_ratios.1)
  have h₂ := abs_bound_zero hg' (hj.mono fun _ hi => hi.outlet.outer_ratios.2)
  have hM : Tendsto (fun i => speed0 (p i) (u i).s (V (C i) (u i).s)) l (𝓝 1) := by
    simpa only [zero_mul,add_zero,sub_zero] using!
      (((he.mul (hr.pow 2)).const_add 1).sub h₁)
  have hF := (((hd.mul hr).const_sub 1).sub
    (((he.mul hr).const_sub 1).mul (hw.mul hr))).div hM one_ne_zero
  norm_num at hF
  have hs : Tendsto (fun i => signal (p i) (V (C i) (u i).s) (u i).s / (u i).s) l (𝓝 1) := by
    apply hF.congr'
    filter_upwards [hj] with i hi
    have hp := hi.outlet.s_pos
    rw [signal_eq _ _ _ (pos_V hi.orbit.2 _).ne',div_right_comm]
    simp only [Pi.div_apply,speed0,P,m₁]
    rw [hi.outlet.hit]
    congr 1
    field_simp
  have hv : Tendsto (fun i => V (C i) (u i).s) l (𝓝 0) := by
    have hx := hw.mul (hr.pow 2)
    rw [zero_mul] at hx
    exact hx.congr' (hj.mono fun _ hi => hi.outlet.hit.symm)
  have hk := (((((hd.const_mul 2).mul hr).const_sub 1).add (he.mul hv)).sub
    ((((he.const_mul 2).mul (hr.pow 2)).sub h₂).mul hs)).div hM one_ne_zero
  norm_num at hk
  apply hs.prodMk_nhds
  apply hk.congr'
  filter_upwards [hj,hM.eventually_ne one_ne_zero] with i hi hh
  exact (signal_deriv (pos_V hi.orbit.2 _).ne' hi.outlet.s_pos.ne' hh).symm

theorem budget : Tendsto (fun i => 300000*(p i).ε^2 + 36*(u i).w^4) atTop (𝓝 0) := by
  have hh := ((h.data.bad.norm.2.1.pow 2).const_mul 300000).add ((h.small.pow 4).const_mul 36)
  norm_num at hh
  exact hh

theorem small_A : ∀ᶠ i in atTop, ∀ x ∈ Icc (u i).s 64, x*A₁ (p i) (C i) x ≤ 1/2 := by
  filter_upwards [h.joined,h.budget.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi hj x hx
  have hh := (le_abs_self _).trans (hi.outlet.Fu_bound hx)
  unfold A₁
  linarith only [hi.outlet.s_pos,hx.1,hh,hj]

theorem jet_lim :
    Tendsto (fun i => (u i).s*(A₁ (p i) (C i) (u i).s + 1)) atTop (𝓝 0) ∧
    Tendsto (fun i => (u i).s^2*D₂ (p i) (C i) (u i)) atTop (𝓝 0) := by
  refine ⟨abs_bound_zero h.budget (h.joined.mono fun _ hi =>
    hi.outlet.Fu_bound ⟨le_rfl,hi.outlet.upper.trans (by norm_num)⟩),?_⟩
  have hh := (h.small.pow 3).const_mul 144
  norm_num at hh
  apply abs_bound_zero hh
  filter_upwards [h.joined,h.small_A] with i hi hj
  exact weighted_distortion hi.outlet.s_pos (hi.outlet.upper.trans (by norm_num))
    (graph_left hi.orbit).cont_Fu (graph_left hi.orbit).cont_Fuu hj fun _ hx =>
      hi.outlet.Fuu_bound hx

end Series

end DH5.Infinity
end
