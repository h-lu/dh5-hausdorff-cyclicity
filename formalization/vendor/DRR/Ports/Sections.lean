module
public import I41
public import Mathlib.Analysis.Calculus.Deriv.Prod
@[expose] public section
/- Adapted from the author's CrossZero.FirstHit, Turns, Arrival, Event,
SmoothHit, Transport, FlightDet. See REUSE.md. Here q is physical y. -/
noncomputable section
open Filter Set Topology I41
namespace DRR
abbrev Plane := ℝ × ℝ
abbrev Orbit := Set Plane

def q (z : Plane) : ℝ := z.2
lemma continuous_q : Continuous q := continuous_snd

def Bottom (z : Plane) : Prop := z.1 = 0 ∧ q z < 1/2

section
variable {γ : ℝ → Plane} {τ : ℝ}

lemma deriv_x {X : QuadField} (h : HasDerivAt γ (X.eval (γ τ)) τ) :
    HasDerivAt (fun t => (γ t).1) (X.eval (γ τ)).1 τ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h
end

def Segment (X : QuadField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt γ (X.eval (γ t)) t

/-- Earliest positive hit, including both the elapsed time and the
actual endpoint. -/
def FirstHit (X : QuadField) (z : Plane) (S : Plane → Prop) (T : ℝ) (w : Plane) : Prop :=
  0 < T ∧ S w ∧ ∃ γ, Segment X γ T ∧ γ 0 = z ∧ γ T = w ∧ ∀ t ∈ Ioo 0 T, ¬S (γ t)

variable {X : QuadField} {γ γ' : ℝ → Plane} {T T' : ℝ} {S : Plane → Prop} {z w w' : Plane}

lemma Segment.unique (h : Segment X γ T) (h' : Segment X γ' T')
    (he : γ 0 = γ' 0) {t : ℝ} (ht : t ∈ Icc 0 T) (ht' : t ∈ Icc 0 T') :
    γ t = γ' t :=
  quadField_ode_unique (X := X) isPreconnected_Icc (left_mem_Icc.mpr ht.1)
    (fun s hs => (h s ⟨hs.1,hs.2.trans ht.2⟩).hasDerivWithinAt)
    (fun s hs => (h' s ⟨hs.1,hs.2.trans ht'.2⟩).hasDerivWithinAt) he _ (right_mem_Icc.mpr ht.1)

lemma Segment.continuousOn (h : Segment X γ T) : ContinuousOn γ (Icc 0 T) :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

lemma Segment.reverse (h : Segment X γ T) :
    Segment ((-1:ℝ) • X) (fun t => γ (T-t)) T := by
  intro t ht
  rw [QuadField.eval_smul,neg_one_smul]
  exact HasDerivAt.comp_const_sub T t (h _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)

lemma Segment.unreverse (h : Segment ((-1:ℝ) • X) γ T) :
    Segment X (fun t => γ (T-t)) T := by
  simpa only [smul_smul,neg_mul_neg,one_mul,one_smul] using h.reverse

lemma FirstHit.time_le (h : FirstHit X z S T w) (h' : FirstHit X z S T' w') :
    T ≤ T' := by
  obtain ⟨hT,_,γ,hd,hz,_,he⟩ := h
  obtain ⟨hT',hw',γ',hd',hz',hw'',_⟩ := h'
  by_contra! hlt
  exact he _ ⟨hT',hlt⟩ (by rwa [hd.unique hd' (hz.trans hz'.symm)
    ⟨hT'.le,hlt.le⟩ (right_mem_Icc.mpr hT'.le),hw''])

theorem FirstHit.unique (h : FirstHit X z S T w) (h' : FirstHit X z S T' w') :
    T = T' ∧ w = w' := by
  have ht := le_antisymm (h.time_le h') (h'.time_le h)
  subst T'
  obtain ⟨hT,_,γ,hd,hz,hw,_⟩ := h
  obtain ⟨_,_,γ',hd',hz',hw',_⟩ := h'
  have hT' := right_mem_Icc.mpr hT.le
  exact ⟨rfl,hw.symm.trans ((hd.unique hd' (hz.trans hz'.symm) hT' hT').trans hw')⟩

end DRR

namespace DRR
variable {X : QuadField} {z w : Plane} {S : Plane → Prop} {T : ℝ}

/-- The support of this deterministic choice is precisely the set of
initial conditions where a first positive hit exists. -/
def Reaches (X : QuadField) (z : Plane) (S : Plane → Prop) : Prop :=
  ∃ u : ℝ × Plane, FirstHit X z S u.1 u.2

def hit (X : QuadField) (z : Plane) (S : Plane → Prop) : ℝ × Plane := by
  classical
  exact if h : Reaches X z S then h.choose else 0

lemma Reaches.spec (h : Reaches X z S) :
    FirstHit X z S (hit X z S).1 (hit X z S).2 := by
  unfold hit
  rw [dite_eq_left h]
  exact h.choose_spec

lemma FirstHit.reaches (h : FirstHit X z S T w) : Reaches X z S := ⟨(T,w),h⟩

lemma FirstHit.eq_hit (h : FirstHit X z S T w) : hit X z S = (T,w) := by
  obtain ⟨ht,hw⟩ := h.reaches.spec.unique h
  exact Prod.ext ht hw

/-- The closed version is used to control the endpoint of the bottom section
under variation. It can be excluded away from the final time on high orbits. -/
def ClosedBottom (z : Plane) : Prop := z.1 = 0 ∧ q z ≤ 1/2

def Clear (X : QuadField) (z : Plane) : Prop :=
  ∃ T > 0, ∃ γ, Segment X γ T ∧ γ 0 = z ∧ Bottom (γ T) ∧
    ∀ t ∈ Ico 0 T, ¬ClosedBottom (γ t)

lemma Clear.reaches (h : Clear X z) : Reaches X z Bottom := by
  obtain ⟨T,hT,γ,hd,hz,hw,hn⟩ := h
  exact ⟨(T,γ T),hT,hw,γ,hd,hz,rfl,fun t ht he => hn t ⟨ht.1.le,ht.2⟩ ⟨he.1,he.2.le⟩⟩


end DRR

namespace DRR

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Scalar implicit time, including uniqueness on a product neighborhood. -/
theorem implicit_time {F : E × ℝ → ℝ} {x : E} {T v : ℝ}
    (hc : ContDiffAt ℝ (⊤ : ℕ∞) F (x,T)) (he : F (x,T) = 0)
    (hd : HasDerivAt (fun t => F (x,t)) v T) (hv : v ≠ 0) :
    ∃ τ : E → ℝ, τ x = T ∧ ContDiffAt ℝ (⊤ : ℕ∞) τ x ∧
      (∀ᶠ p in 𝓝 x, F (p,τ p) = 0) ∧
      (∀ᶠ z in 𝓝 (x,T), F z = 0 ↔ τ z.1 = z.2) := by
  have hin : HasFDerivAt (fun t : ℝ => (x,t)) (ContinuousLinearMap.inr ℝ E ℝ) T :=
    ((hasFDerivAt_const x T).prodMk (hasFDerivAt_id T)).congr_fderiv
      (ContinuousLinearMap.ext fun w => by simp)
  have hi : (fderiv ℝ F (x,T) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply isInvertible_of_apply_one_ne_zero
    exact (((hc.differentiableAt (by simp)).hasFDerivAt.comp T hin).hasDerivAt.unique hd).trans_ne hv
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    hc.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · simpa only [he] using hc.eventually_apply_implicitFunction hn hi
  · simpa only [he] using hc.eventually_apply_eq_iff_implicitFunction hn hi

end

section
variable {A : Type*} [TopologicalSpace A] {a : A} {τ : A → ℝ}

lemma eventually_varying_interval {P : A → ℝ → Prop}
    (ht : ContinuousAt τ a) (ht0 : 0 < τ a)
    (h : ∀ t ∈ Icc 0 (τ a), ∀ᶠ z in 𝓝 (a,t), P z.1 z.2) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 (τ b), P b t := by
  have he : ∀ᶠ b in 𝓝 a, ∀ s ∈ Icc (0:ℝ) 1, P b (s * τ b) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hst : s * τ a ∈ Icc 0 (τ a) :=
      ⟨mul_nonneg hs.1 ht0.le,mul_le_of_le_one_left ht0.le hs.2⟩
    have hc : ContinuousAt (fun z : A × ℝ => (z.1,z.2*τ z.1)) (a,s) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (ht.comp continuousAt_fst))
    exact hc.eventually (h _ hst)
  filter_upwards [he,ht.eventually (lt_mem_nhds ht0)] with b hb hp t htb
  have ht' : t/τ b ∈ Icc (0:ℝ) 1 := ⟨div_nonneg htb.1 hp.le,(div_le_one hp).mpr htb.2⟩
  simpa only [div_mul_cancel₀ _ hp.ne'] using hb _ ht'

lemma isClosed_closedBottom : IsClosed {z | ClosedBottom z} := by
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_q continuous_const)

/-- No new earlier bottom hit can enter a compact part of the flight,
and there is just one zero near the final time. -/
lemma eventually_no_earlier {F : A × ℝ → Plane} (ht : ContinuousAt τ a)
    (ht0 : 0 < τ a) (hc : ∀ t ∈ Icc 0 (τ a), ContinuousAt F (a,t))
    (hno : ∀ t ∈ Ico 0 (τ a), ¬ ClosedBottom (F (a,t)))
    (hu : ∀ᶠ z in 𝓝 (a,τ a), (F z).1 = 0 ↔ τ z.1 = z.2) :
    ∀ᶠ b in 𝓝 a, ∀ t ∈ Ico 0 (τ b), ¬ ClosedBottom (F (b,t)) := by
  have he : ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 (τ b), ClosedBottom (F (b,t)) → τ b = t := by
    apply eventually_varying_interval ht ht0
    intro t hi
    rcases hi.2.eq_or_lt with h|h
    · subst t
      exact hu.mono fun _ he' h' => he'.mp h'.1
    · have hn : F (a,t) ∈ {z | ClosedBottom z}ᶜ := hno t ⟨hi.1,h⟩
      filter_upwards [(hc t hi).eventually (isClosed_closedBottom.isOpen_compl.mem_nhds hn)]
        with z hz
      exact fun h' => (hz h').elim
  filter_upwards [he] with b hb t hi hn
  exact hi.2.ne' (hb _ ⟨hi.1,hi.2.le⟩ hn)

end
end DRR

namespace DRR

variable {X : QuadField} {z : Plane} {γ : ℝ → Plane} {T : ℝ}

theorem Segment.flow (hd : Segment X γ T) (hT : 0 < T) (hz : γ 0 = z) :
    ∃ a b : ℝ, a < 0 ∧ T < b ∧ ∃ u : ℝ → Plane, ∃ Φ : QuadFlow a b X z u,
      (∀ t ∈ Icc 0 T, u t = γ t) ∧ (∀ t ∈ Icc 0 T, Φ.flow (X,z) t = γ t) := by
  obtain ⟨ε,hε,u,hu,he⟩ := quadField_extend_Icc X hT.le hd
  have ha := neg_lt_zero.mpr hε
  have hb : T < T+ε := by linarith
  obtain ⟨Φ⟩ := exists_quadFlow ha (hT.trans hb) ((he 0 (left_mem_Icc.mpr hT.le)).trans hz) hu
  exact ⟨_,_,ha,hb,u,Φ,he,fun t ht =>
    (Φ.flow_self _ ⟨ha.le.trans ht.1,ht.2.trans hb.le⟩).trans (he _ ht)⟩

abbrev Initial := QuadField × Plane

def bottomHit (w : Initial) : ℝ × Plane := hit w.1 w.2 Bottom

lemma clear_hit_time (h : Clear X z) :
    ∃ γ, Segment X γ (bottomHit (X,z)).1 ∧ γ 0 = z ∧
      γ (bottomHit (X,z)).1 = (bottomHit (X,z)).2 ∧
      ∀ t ∈ Ico 0 (bottomHit (X,z)).1, ¬ClosedBottom (γ t) := by
  obtain ⟨T,hT,γ,hd,hz,hb,hn⟩ := h
  have he : FirstHit X z Bottom T (γ T) :=
    ⟨hT,hb,γ,hd,hz,rfl,fun t ht he' => hn t ⟨ht.1.le,ht.2⟩ ⟨he'.1,he'.2.le⟩⟩
  simp only [bottomHit,he.eq_hit]
  exact ⟨γ,hd,hz,rfl,hn⟩

/-- The transverse part of the domain of clear bottom shots is open;
the time and endpoint are jointly smooth there. -/
theorem Clear.smooth (h : Clear X z)
    (htr : (X.eval (bottomHit (X,z)).2).1 ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) bottomHit (X,z) ∧
    ∀ᶠ w : Initial in 𝓝 (X,z), Clear w.1 w.2 := by
  let T := (bottomHit (X,z)).1
  obtain ⟨γ,hd,hz,he,hn⟩ := clear_hit_time h
  have hT : 0 < T := h.reaches.spec.1
  have hw : Bottom (γ T) := he.symm ▸ h.reaches.spec.2.1
  obtain ⟨a,b,ha,hb,u,Φ,_,hΦ⟩ := hd.flow hT hz
  let F : Initial × ℝ → Plane := fun v => Φ.flow v.1 v.2
  have hc (t) (ht : t ∈ Icc 0 T) : ContDiffAt ℝ (⊤ : ℕ∞) F ((X,z),t) := by
    have hcd := Φ.flow_joint_contDiffAt t ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
    exact hcd.comp ((X,z),t) (contDiffAt_snd.prodMk contDiffAt_fst)
  have ht := right_mem_Icc.mpr hT.le
  have hend : F ((X,z),T) = γ T := hΦ _ ht
  have hv : (X.eval (F ((X,z),T))).1 ≠ 0 := by rw [hend]; exact he.symm ▸ htr
  have hdF : HasDerivAt (fun t => (F ((X,z),t)).1) (X.eval (F ((X,z),T))).1 T :=
    deriv_x (Φ.flow_hasDerivAt.self_of_nhds T ⟨ha.trans hT,hb⟩)
  obtain ⟨τ,hτ,hcd,hi,hu⟩ := implicit_time (hc _ ht).fst (by rw [hend]; exact hw.1) hdF hv
  have hτp : 0 < τ (X,z) := hτ.symm ▸ hT
  have hτb : τ (X,z) < b := hτ.symm ▸ hb
  have hno : ∀ᶠ w : Initial in 𝓝 (X,z), ∀ t ∈ Ico 0 (τ w), ¬ClosedBottom (F (w,t)) := by
    apply eventually_no_earlier hcd.continuousAt hτp
    · rw [hτ]
      exact fun t ht' => (hc t ht').continuousAt
    · rw [hτ]
      intro t ht'
      change ¬ClosedBottom (Φ.flow (X,z) t)
      rw [hΦ _ ⟨ht'.1,ht'.2.le⟩]
      exact hn _ ht'
    · rwa [hτ]
  let G : Initial → Plane := fun w => F (w,τ w)
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) G (X,z) :=
    (hc (τ (X,z)) (by rwa [hτ])).comp (f := fun w : Initial => (w,τ w)) (X,z)
      (contDiffAt_id.prodMk hcd)
  have hb' : q (G (X,z)) < 1/2 := by
    unfold G
    rw [hτ,hend]
    exact hw.2
  have heq : ∀ᶠ w : Initial in 𝓝 (X,z), bottomHit w = (τ w,G w) ∧ Clear w.1 w.2 := by
    filter_upwards [hcd.continuousAt.eventually (Ioo_mem_nhds hτp hτb),hi,hno,
      (continuous_q.continuousAt.comp hg.continuousAt).eventually (gt_mem_nhds hb'),
      Φ.flow_zero,Φ.flow_hasDerivAt] with w htw hiw hnw hbw hzw hdw
    have hseg : Segment w.1 (Φ.flow w) (τ w) :=
      fun t ht' => hdw t ⟨ha.trans_le ht'.1,ht'.2.trans_lt htw.2⟩
    have hbot : Bottom (G w) := ⟨hiw,hbw⟩
    have hhit : FirstHit w.1 w.2 Bottom (τ w) (G w) :=
      ⟨htw.1,hbot,Φ.flow w,hseg,hzw,rfl,fun t ht' hb'' =>
        hnw t ⟨ht'.1.le,ht'.2⟩ ⟨hb''.1,hb''.2.le⟩⟩
    exact ⟨hhit.eq_hit,τ w,htw.1,Φ.flow w,hseg,hzw,hbot,hnw⟩
  exact ⟨(hcd.prodMk hg).congr_of_eventuallyEq (heq.mono fun _ e => e.1),
    heq.mono fun _ e => e.2⟩

end DRR

open DRR
namespace I41.QuadFlow
variable {X : QuadField} {z : Plane} {u : ℝ → Plane} {a b T : ℝ}
    (Φ : QuadFlow a b X z u)

def transport (T : ℝ) : Plane →L[ℝ] Plane := fderiv ℝ (fun v => Φ.flow (X,v) T) z

lemma transport_deriv (h : T ∈ Ioo a b) :
    HasFDerivAt (fun v => Φ.flow (X,v) T) (Φ.transport T) z := by
  have hc := (Φ.flow_joint_contDiffAt T h).differentiableAt (by simp)
  exact (hc.comp (f := fun v => (T,X,v)) z (by fun_prop)).hasFDerivAt

lemma tangent (ha : a < 0) (hT : 0 < T) (hb : T < b) :
    Φ.transport T (X.eval z) = X.eval (Φ.flow (X,z) T) := by
  let γ := Φ.flow (X,z)
  have h0 : γ 0 = z := Φ.flow_zero.self_of_nhds
  have hd : ∀ t ∈ Ioo a b, HasDerivAt γ (X.eval (γ t)) t :=
    Φ.flow_hasDerivAt.self_of_nhds
  have h₀ := hd 0 ⟨ha,hT.trans hb⟩
  rw [h0] at h₀
  have ht : T ∈ Ioo a b := ⟨ha.trans hT,hb⟩
  have hh : HasDerivAt (fun s => Φ.flow (X,γ s) T) (Φ.transport T (X.eval z)) 0 :=
    (show HasFDerivAt (fun v => Φ.flow (X,v) T) (Φ.transport T) (γ 0) by
      rw [h0]; exact Φ.transport_deriv ht).comp_hasDerivAt 0 h₀
  have hγ : Tendsto (fun s => (X,γ s)) (𝓝 0) (𝓝 (X,z)) := by
    simpa only [h0] using (tendsto_const_nhds (x := X)).prodMk_nhds h₀.continuousAt.tendsto
  have hs : (fun s => Φ.flow (X,γ s) T) =ᶠ[𝓝 0] (fun s => γ (T+s)) := by
    filter_upwards [hγ.eventually Φ.flow_zero,hγ.eventually Φ.flow_hasDerivAt,
      Ioo_mem_nhds ha (sub_pos.mpr hb)] with s hz hs hs'
    refine quadField_ode_unique (X := X) (γ₁ := Φ.flow (X,γ s)) (γ₂ := fun t => γ (t+s))
      isPreconnected_Icc (left_mem_Icc.mpr hT.le) ?_ ?_ ?_ _ (right_mem_Icc.mpr hT.le)
    · exact fun t h => (hs t ⟨ha.trans_le h.1,h.2.trans_lt hb⟩).hasDerivWithinAt
    · intro t h
      have hi : t+s ∈ Ioo a b := ⟨by linarith [h.1,hs'.1],by linarith [h.2,hs'.2]⟩
      exact ((hd _ hi).comp_add_const t s).hasDerivWithinAt
    · simpa using hz
  exact (hh.congr_of_eventuallyEq hs.symm).unique
    (HasDerivAt.comp_const_add T 0 (by simpa only [add_zero] using hd T ht :
      HasDerivAt γ (X.eval (γ T)) (T+0)))

lemma moving_deriv {x : ℝ → Plane} {τ : ℝ → ℝ} {x' : Plane} {s τ' : ℝ}
    (hx : x s = z) (ht : τ s = T) (hT : T ∈ Ioo a b)
    (hdx : HasDerivAt x x' s) (hdt : HasDerivAt τ τ' s) :
    HasDerivAt (fun r => Φ.flow (X,x r) (τ r))
      (Φ.transport T x' + τ' • X.eval (Φ.flow (X,z) T)) s := by
  let F : Plane × ℝ → Plane := fun p => Φ.flow (X,p.1) p.2
  have hf : DifferentiableAt ℝ F (z,T) :=
    ((Φ.flow_joint_contDiffAt T hT).differentiableAt (by simp)).comp
      (f := fun p : Plane × ℝ => (p.2,X,p.1)) (z,T) (by fun_prop)
  have hinl : HasFDerivAt (fun v : Plane => (v,T)) (ContinuousLinearMap.inl ℝ Plane ℝ) z :=
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const T z)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by simp)
  have hinr : HasFDerivAt (fun t : ℝ => (z,t)) (ContinuousLinearMap.inr ℝ Plane ℝ) T :=
    ((hasFDerivAt_const z T).prodMk (hasFDerivAt_id T)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by simp)
  have hx' : fderiv ℝ F (z,T) ∘L ContinuousLinearMap.inl ℝ Plane ℝ = Φ.transport T :=
    (hf.hasFDerivAt.comp z hinl).fderiv.symm
  have ht' : (fderiv ℝ F (z,T) ∘L ContinuousLinearMap.inr ℝ Plane ℝ) 1 =
      X.eval (Φ.flow (X,z) T) := ((hf.hasFDerivAt.comp T hinr).hasDerivAt).unique
    (Φ.flow_hasDerivAt.self_of_nhds T hT)
  have he : HasFDerivAt F (fderiv ℝ F (z,T)) (x s,τ s) := by rw [hx,ht]; exact hf.hasFDerivAt
  have hs : (x',τ') = ContinuousLinearMap.inl ℝ Plane ℝ x' +
      τ' • ContinuousLinearMap.inr ℝ Plane ℝ 1 := by ext <;> simp
  refine (he.comp_hasDerivAt s (hdx.prodMk hdt)).congr_deriv ?_
  rw [hs,map_add,map_smul,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
    hx',ht']

end I41.QuadFlow

namespace DRR

variable {X : QuadField} {γ : ℝ → Plane} {x y : ℝ → Plane} {τ : ℝ → ℝ}
    {s τ' : ℝ} {x' y' : Plane}

theorem Segment.det (h : Segment X γ (τ s)) (hT : 0 < τ s)
    (hz : γ 0 = x s) (hw : γ (τ s) = y s)
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (ht : HasDerivAt τ τ' s)
    (hv : ∀ᶠ r in 𝓝 s, ∃ u, Segment X u (τ r) ∧ u 0 = x r ∧ u (τ r) = y r) :
    det2 (X.eval (y s)) y' =
      Real.exp (∫ t in (0:ℝ)..τ s, X.div (γ t)) * det2 (X.eval (x s)) x' := by
  obtain ⟨a,b,ha,hb,u,Φ,hu,hΦ⟩ := h.flow hT hz
  have he := (hΦ _ (right_mem_Icc.mpr hT.le)).trans hw
  have hxo : Tendsto (fun r => (X,x r)) (𝓝 s) (𝓝 (X,x s)) :=
    tendsto_const_nhds.prodMk_nhds hx.continuousAt.tendsto
  have heq : y =ᶠ[𝓝 s] (fun r => Φ.flow (X,x r) (τ r)) := by
    filter_upwards [hv,hxo.eventually Φ.flow_zero,hxo.eventually Φ.flow_hasDerivAt,
      ht.continuousAt.eventually (Ioo_mem_nhds hT hb)] with r hr h0 hd hr'
    obtain ⟨η,hη,hη₀,hη₁⟩ := hr
    have hseg : Segment X (Φ.flow (X,x r)) (τ r) :=
      fun t hi => hd t ⟨ha.trans_le hi.1,hi.2.trans_lt hr'.2⟩
    exact hη₁.symm.trans (hη.unique hseg (hη₀.trans h0.symm)
      (right_mem_Icc.mpr hr'.1.le) (right_mem_Icc.mpr hr'.1.le))
  have hd := (Φ.moving_deriv rfl rfl ⟨ha.trans hT,hb⟩ hx ht).congr_of_eventuallyEq heq
  have he' := hd.unique hy
  have htan := Φ.tangent ha hT hb
  rw [he] at he' htan
  have hint : (∫ t in (0:ℝ)..τ s, X.div (u t)) = ∫ t in (0:ℝ)..τ s, X.div (γ t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun t hi => congrArg X.div (hu _ hi)
  rw [← he']
  calc
    _ = det2 (X.eval (y s)) (Φ.transport (τ s) x') := by
      simp only [det2_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    _ = _ := by
      rw [← htan,det2_map_eq_det2_mul]
      have hl := Φ.flow_liouville (τ s) ⟨(ha.trans hT).le,hb.le⟩
      rw [hint] at hl
      exact congrArg (· * det2 (X.eval (x s)) x') hl

theorem FirstHit.det {S : Plane → Prop}
    (hv : ∀ᶠ r in 𝓝 s, FirstHit X (x r) S (τ r) (y r))
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (ht : HasDerivAt τ τ' s) :
    ∃ γ, Segment X γ (τ s) ∧ γ 0 = x s ∧ γ (τ s) = y s ∧
      (∀ t ∈ Ioo 0 (τ s), ¬S (γ t)) ∧
      det2 (X.eval (y s)) y' =
        Real.exp (∫ t in (0:ℝ)..τ s, X.div (γ t)) * det2 (X.eval (x s)) x' := by
  obtain ⟨hT,_,γ,hd,hz,hw,hn⟩ := hv.self_of_nhds
  refine ⟨γ,hd,hz,hw,hn,hd.det hT hz hw hx hy ht ?_⟩
  filter_upwards [hv] with r hr
  obtain ⟨_,_,η,hη,hη₀,hη₁,_⟩ := hr
  exact ⟨η,hη,hη₀,hη₁⟩

end DRR
