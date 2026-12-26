module

public import Solution.LegControl

/-! ### Uniform regular left and right section maps -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

def leftSet : Set ℝ := Icc (1/4) (3/4)
def rightSet (J : Cuts) (r : ℝ) : Set ℝ := Icc (reference J-r) (reference J+r)

theorem mem_right {J : Cuts} {r s : ℝ} :
    s ∈ rightSet J r ↔ |s-reference J| ≤ r := by
  simp only [rightSet,mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

variable {L : Law} {J : Cuts} {κ δ M r j x y : ℝ} {q : Param}

theorem left_section (L : Law) (hZ : Real.exp J.Z ≤ 1/8) (hN : 1 < J.N)
    (hδ : 2/J.N < δ/4) :
    ∃ K, 1 < K ∧ ∀ᶠ q in 𝓝 center, ∀ x ∈ leftSet,
      L.Controlled J (-1) K (q,x) ∧ |L.leg J q (-1) x-1| ≤ δ/4 := by
  apply uniform_bound (show IsCompact leftSet from isCompact_Icc)
  intro x hx
  have h := model_left L hZ hN hx
  have hh : 0 < signed (-1) J.Z+x := by
    unfold signed; change x ∈ Icc (1/4:ℝ) (3/4) at hx; linarith only [hZ,hx.1]
  have he : |L.leg J center (-1) x-1| < δ/4 := by
    rw [h.model rfl]; exact (base_left hZ hN hx).trans_lt hδ
  have ht := (h.cont.sub continuousAt_const).abs.eventually_lt_const he
  filter_upwards [h.controlled (.inr rfl) (one_pos.trans hN) hh,tendsto_snd.eventually ht]
    with z hz hu
  exact ⟨hz,hu.le⟩

theorem right_section (L : Law) (hZ : Real.exp J.Z ≤ 1/8) (hN : 1 < J.N) :
    ∃ K, 1 < K ∧ ∃ r > 0, ∀ᶠ q in 𝓝 center, ∀ x ∈ rightSet J r,
      L.Controlled J 1 K (q,x) := by
  have h := model_right L hZ hN
  have hs : 0 < signed 1 J.Z+reference J := by unfold signed reference; linarith
  obtain ⟨K,hK,hk⟩ := shrink (h.controlled (.inl rfl) (one_pos.trans hN) hs)
    (Eventually.of_forall fun _ => trivial)
  obtain ⟨r,hr,hh⟩ := close_joint (P := fun q x => L.Controlled J 1 K (q,x))
    (hk.mono fun _ hi => hi.1)
  refine ⟨K,hK,r,hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds center hr] with q hq x hx
  exact hh q (close_dist.mpr (Metric.mem_ball.mp hq).le) x (mem_right.mp hx)

structure SectionMap (L : Law) (J : Cuts) (q : Param) (j K : ℝ) (S : Set ℝ) : Prop where
  sign : sense j
  large : 1 < K
  interval : S.OrdConnected
  data : ∀ s ∈ S, L.Controlled J j K (q,s)

variable {S : Set ℝ} (h : L.SectionMap J q j M S)
include h

theorem SectionMap.shift (hx : x ∈ S) (hy : y ∈ S) :
    ∃ α ∈ Icc (1/M) M, L.leg J q j y-L.leg J q j x = α*(j*(y-x)) := by
  have hh : ∀ t ∈ uIcc x y, ∃ d ∈ Icc (1/M) M,
      HasDerivAt (fun s => j*L.leg J q j s) d t := by
    intro t ht
    obtain ⟨d,hd,ha,hb⟩ := (h.data t (h.interval.uIcc_subset hx hy ht)).slope
    exact ⟨_,⟨ha,hb⟩,hd.const_mul _⟩
  obtain ⟨α,hα,he⟩ := slope_of_bounds hh
  refine ⟨α,hα,?_⟩
  rcases h.sign with rfl|rfl <;> linarith only [he]

theorem SectionMap.lip (hx : x ∈ S) (hy : y ∈ S) :
    |L.leg J q j y-L.leg J q j x| ≤ M*|y-x| := by
  obtain ⟨α,hα,he⟩ := h.shift hx hy
  have hp := one_pos.trans h.large
  rw [he,abs_mul,abs_mul,abs_of_pos (show 0 < α from (one_div_pos.mpr hp).trans_le hα.1),
    show |j|=1 by rcases h.sign with rfl|rfl <;> simp,one_mul]
  exact mul_le_mul_of_nonneg_right hα.2 (abs_nonneg _)

theorem SectionMap.tilt (hx : x ∈ S) (hy : y ∈ S) :
    |L.leg J q j y-L.leg J (q.1,q.2.1,0) j x| ≤ M*|y-x|+M*|q.2.2| :=
  (abs_sub_le _ (L.leg J q j x) _).trans (add_le_add (h.lip hx hy) (h.data _ hx).tilt)

end DH5.Three.Law
end
