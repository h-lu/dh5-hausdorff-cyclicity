module

public import Solution.ShotLip

/-! ### Uniform regularity over the slanted chart across the upper vertical -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

structure Basic (L : Law) : Prop where
  middle : a < L.b
  limit : L.b < 3/4
  positive : 0 < L.τ
  small : L.τ < 1
  height : 0 < L.h
  short : L.h < 1/16

variable (L : Law)
def angular (p : (Param × ℝ) × ℝ) :=
  let q := p.1.1
  let r := p.1.2
  let t := p.2
  (-t)^2*r+L.D q (-t) (L.height t) (q.2.1*r)

def scaled (p : (Param × ℝ) × ℝ) :=
  let q := p.1.1
  let w := q.2.1*p.1.2
  let t := p.2
  (-(L.V q (-t) (L.height t) w - 3/4 * L.U q (-t) (L.height t) w)) / L.angular p

variable {L} {t e c d δ M : ℝ} {q : Param}

theorem Basic.angular (h : L.Basic) (ht : t ∈ Icc (-1:ℝ) 1) :
    0 < L.angular ((center,0),t) := by
  simp only [Law.angular,center,mul_zero,zero_add,L.roots]
  have hu (x : ℝ) (hx : x ∈ Icc a 1) : 0 < L.height t-x*(-t) := by
    have hp := mul_le_mul (show |x-3/4| ≤ 1/4 from abs_le.mpr (by
      unfold a at hx; constructor <;> linarith only [hx.1,hx.2])) (abs_le.mpr ht) (abs_nonneg _)
      (by norm_num)
    rw [← abs_mul] at hp
    unfold Law.height
    linarith only [h.height,(abs_le.mp hp).1]
  have ha : a ≤ 1 := by norm_num [a]
  exact mul_pos (mul_pos (mul_pos h.positive (hu a ⟨le_rfl,ha⟩))
    (hu L.b ⟨h.middle.le,by linarith only [h.limit]⟩)) (hu 1 ⟨ha,le_rfl⟩)

theorem scaled_smooth {p : (Param × ℝ) × ℝ} (hp : 0 < L.angular p) :
    ContDiffAt ℝ 1 L.scaled p := by
  unfold scaled
  apply ContDiffAt.div
  · dsimp [U,V,P,Q,A,B,H,height]; fun_prop
  · unfold angular D P Q A B H height; fun_prop
  exact hp.ne'

structure RoofBound (L : Law) (δ M : ℝ) : Prop where
  rad : 0 < δ
  large : 1 < M
  pos : ∀ p : Param × ℝ, dist p (center,0) ≤ δ → ∀ t ∈ Icc (-1:ℝ) 1, 0 < L.angular (p,t)
  size : ∀ p : Param × ℝ, dist p (center,0) ≤ δ → ∀ t ∈ Icc (-1:ℝ) 1,
    |L.scaled (p,t)| ≤ M
  lip : ∀ p v : Param × ℝ, dist p (center,0) ≤ δ → dist v (center,0) ≤ δ →
    ∀ t ∈ Icc (-1:ℝ) 1, |L.scaled (p,t)-L.scaled (v,t)| ≤ M * dist p v

theorem Basic.roof (h : L.Basic) : ∃ δ M, L.RoofBound δ M := by
  let x : Param × ℝ := (center,0)
  let R := fun (M : ℝ) (y : (Param × ℝ) × Param × ℝ) (t : ℝ) =>
    0 < L.angular (y.1,t) ∧ |L.scaled (y.1,t)| ≤ M ∧
    |L.scaled (y.1,t)-L.scaled (y.2,t)| ≤ M * dist y.1 y.2
  have he : ∃ M, 1 < M ∧ ∀ᶠ y in 𝓝 (x,x), ∀ t ∈ Icc (-1:ℝ) 1, R M y t := by
    apply uniform_bound isCompact_Icc
    intro t ht
    let l := (atTop : Filter ℝ) ×ˢ 𝓝 ((x,x),t)
    have h₁ : Tendsto (fun y => (y.2.1.1,y.2.2)) l (𝓝 (x,t)) :=
      tendsto_snd.fst_nhds.fst_nhds.prodMk_nhds tendsto_snd.snd_nhds
    have h₂ : Tendsto (fun y => (y.2.1.2,y.2.2)) l (𝓝 (x,t)) :=
      tendsto_snd.fst_nhds.snd_nhds.prodMk_nhds tendsto_snd.snd_nhds
    have ha : Continuous L.angular := by unfold Law.angular D P Q A B H Law.height; fun_prop
    have hp : 0 < L.angular (x,t) := h.angular ht
    have hc := scaled_smooth hp
    filter_upwards [((ha.tendsto _).comp h₁).eventually_const_lt hp,
      joint_bound hc.continuousAt tendsto_fst h₁,joint_lip hc tendsto_fst h₁ h₂] with y hy hu hv
    exact ⟨hy,hu,by rwa [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at hv⟩
  obtain ⟨M,hM,hk⟩ := he
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hk
  have hw {p v} (hp : dist p x ≤ r/2) (hv : dist v x ≤ r/2) :=
    hh (y := (p,v)) (by rw [Prod.dist_eq]; exact (max_le hp hv).trans_lt (half_lt_self hr))
  exact ⟨r/2,M,half_pos hr,hM,fun _ hp t ht => (hw hp hp _ ht).1,
    fun _ hp t ht => (hw hp hp _ ht).2.1,fun _ _ hp hv t ht => (hw hp hv _ ht).2.2⟩

end DH5.Three.Law
end
