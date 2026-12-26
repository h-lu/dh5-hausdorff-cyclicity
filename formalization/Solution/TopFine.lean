module

public import Solution.Fine

/-! ### Derivative of the normal coefficient on the upper chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide

open Track Infinity
open Upper (Pack pack unpack)

def Rt (p : Params) (c s u : ℝ) :=
  ((E p c*c-D p c)*Upper.f p s u-N p c s*(-u-p.a₁+2*p.a₀*s))/(Upper.f p s u)^2

theorem R_d {p : Params} {c s u : ℝ} (hf : Upper.f p s u ≠ 0) :
    HasDerivAt (fun t => R p c t u) (Rt p c s u) s := by
  have hh := hasDerivAt_id' s
  have hn : HasDerivAt (N p c) (E p c*c-D p c) s := by
    simpa only [mul_one] using!
      ((((hh.const_mul c).const_add 1).const_mul (E p c)).sub (hh.const_mul (D p c)))
  have hu : HasDerivAt (fun t => Upper.f p t u) (-u-p.a₁+2*p.a₀*s) s := by
    convert! (((((hh.const_sub 1).mul_const u).add_const 1).add_const p.a₂).sub
      (hh.const_mul p.a₁)).add ((hh.pow 2).const_mul p.a₀) using 1
    ring
  exact (hn.fun_div hu hf).sub_const _

theorem top_deriv {p : Params} {c a t x : ℝ} (h : LSimple p c) (hc : 0 < c) (hz : G p c = 0)
    (hf : Upper.f p x (Upper.height a t) ≠ 0) :
    deriv (Upper.A p a t) x = R p c x (Upper.height a t)+Rt p c x (Upper.height a t)*
      (x-high p c (Upper.height a t)) := by
  let w := Upper.height a t
  have hh : Upper.A p a t =ᶠ[𝓝 x] fun s => R p c s w*(s-high p c w)+w/(c*J p c) := by
    have hu : Continuous (fun s => Upper.f p s w) := by unfold Upper.f; fun_prop
    filter_upwards [hu.continuousAt.eventually_ne hf] with s hs
    have he := top h hc hs
    rw [hz,zero_mul,add_zero] at he
    exact sub_eq_iff_eq_add.mp he
  rw [hh.deriv_eq]
  exact (((R_d (c := c) hf).fun_mul ((hasDerivAt_id' x).sub_const (high p c w))).add_const
    (w/(c*J p c))).deriv.trans (by simp [w,add_comm])

theorem projected_deriv {p : Params} {c x : ℝ} (h : LSimple p c) (hc : 0 < c)
    (hz : G p c = 0) (hf : Upper.f p x 0 ≠ 0) :
    deriv (Upper.B p) x = R p c x 0+Rt p c x 0*(x-high p c 0) := by
  rw [show Upper.B p = Upper.A p 0 0 by funext t; simp [Upper.B,Upper.A,Upper.height]]
  simpa [Upper.height] using! top_deriv (a := 0) (t := 0) (x := x) h hc hz
    (by simpa [Upper.height] using hf)

def quality (p : Params) (c : ℝ) (C : Orbit) (u : Cuts) (t : ℝ) :=
  Fine (R p c (u.top.x t) (Ht C u t)) (R p c (u.top.y t) 0)
    (Rt p c (u.top.x t) (Ht C u t)) (Rt p c (u.top.y t) 0)
    (Track.decay (width C u) t)

theorem quality_lim {p : ℕ → Params} {C : ℕ → Orbit} {c : ℕ → ℝ} {u : ℕ → Cuts}
    (h : Series p C u) (hc : Tendsto c atTop (𝓝 1)) (hl : ∀ᶠ i in atTop, LSimple (p i) (c i)) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc 0 (Time (C i) (u i)), quality (p i) (c i) (C i) (u i) t := by
  apply along_choices (P := fun i t => t ∈ Icc 0 (Time (C i) (u i)))
  intro l ht hs
  let b := fun v : ℕ × ℝ => width (C v.1) (u v.1)
  let r := fun v : ℕ × ℝ => Real.exp (-v.2/4)
  let x := fun v : ℕ × ℝ => (u v.1).top.x v.2
  let y := fun v : ℕ × ℝ => (u v.1).top.y v.2
  let w := fun v : ℕ × ℝ => Ht (C v.1) (u v.1) v.2
  have hh := (ht.eventually (reference h hc hl)).and hs
  obtain ⟨z,hz⟩ := finite_limit (f := x) (hh.mono fun _ hi => hi.1.x hi.2)
  have hu : ∀ᶠ v in l, 0 ≤ b v ∧ r v ≤ 1 ∧ |y v-x v| ≤ b v^2*r v ∧ |w v| ≤ b v^2*r v := by
    filter_upwards [hh] with v hv
    obtain ⟨j,hi⟩ := hv
    refine ⟨j.width_pos.le,Real.exp_le_one_iff.mpr (by linarith only [hi.1]),?_,j.height_le hi.1⟩
    unfold b; rw [j.width_sq]
    exact j.joined.front.transit.near _ hi
  have hb : Tendsto b l (𝓝 0) := (width_lim h).comp ht
  have hy : Tendsto y l (𝓝 z) := small_pair (r := r) hz hb (hu.mono fun _ hi => ⟨hi.2.1,hi.2.2.1⟩)
  have hw : Tendsto w l (𝓝 0) := small_pair (x := fun _ => 0) (r := r) tendsto_const_nhds hb
    (hu.mono fun _ hi => ⟨hi.2.1,by rw [sub_zero]; exact hi.2.2.2⟩)
  let K := fun v : Pack × ℝ × ℝ × ℝ => R (unpack v.1) v.2.1 v.2.2.1 v.2.2.2
  let D := fun v : Pack × ℝ × ℝ × ℝ => Rt (unpack v.1) v.2.1 v.2.2.1 v.2.2.2
  have hp := (Upper.pack_limit h.data.bad.toSequence).comp ht
  apply fine_lim (K := K) (D := D) _ _ _ _ (hp.prodMk_nhds ((hc.comp ht).prodMk_nhds (hz.prodMk_nhds hw)))
    (hp.prodMk_nhds ((hc.comp ht).prodMk_nhds (hy.prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))))) hb
    (r := r) (hu.mono fun _ hi => ⟨hi.1,(Real.exp_pos _).le⟩)
  · filter_upwards [hu] with v hv
    simpa [Prod.dist_eq,Real.dist_eq,abs_sub_comm] using And.intro hv.2.2.1 hv.2.2.2
  all_goals simp only [K,D,R,Rt,N,E,D_eq,Upper.f,unpack]
  all_goals first | fun_prop (disch := norm_num) | norm_num

end DH5.Guide
end
