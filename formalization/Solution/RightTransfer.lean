module

public import Solution.JetLimits

/-! ### The regular transfer from the upper cut back to slope −64 -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Finite

open Chart Scalar

theorem jet_limits {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {x y : ℝ}
    {p : ι → Params} {w : ι → ℝ → ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hw : ∀ᶠ i in l, Graph (p i) (w i))
    (hg : ∀ η > 0, ∀ᶠ i in l, ∀ s ∈ uIcc (a i) (b i),
      |Fu (p i) s (w i s) + 1| ≤ η ∧ |Fuu (p i) s (w i s)| ≤ η) :
    Tendsto (fun i => amplitude (fun s => Fu (p i) s (w i s)) (a i) (b i)) l (𝓝 (Real.exp (x-y))) ∧
    Tendsto (fun i => distortion (fun s => Fu (p i) s (w i s))
      (fun s => Fuu (p i) s (w i s)) (a i) (b i)) l (𝓝 0) ∧
    Tendsto (fun i => Fu (p i) (a i) (w i (a i))) l (𝓝 (-1)) := by
  refine ⟨?_,?_,?_⟩
  · rw [show x-y = (y-x)*(-1) by ring]
    apply amplitude_limit ha hb (hw.mono fun _ hi => hi.cont_Fu.continuousOn)
    intro η he
    exact (hg _ he).mono fun _ hi s hs => by rw [sub_neg_eq_add]; exact (hi s hs).1
  · apply distortion_limit ha hb
    · filter_upwards [hg _ one_pos] with i hi s hs
      obtain ⟨hl,hr⟩ := abs_le.mp (hi _ hs).1
      rw [abs_le]; constructor <;> linarith only [hl,hr]
    exact fun _ he => (hg _ he).mono fun _ hi s hs => (hi s hs).2
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hg _ (half_pos he)] with i hi
  rw [Real.dist_eq,sub_neg_eq_add]
  exact (hi _ left_mem_uIcc).1.trans_lt (half_lt_self he)

def Output (p : Params) (C : Orbit) (b : ℝ) (z : ℝ → ℝ) :=
  Exit ((-1:ℝ) • normalField p) point (slope b) (-64) (U C) (fun s => Fu p s (U C s))
    (fun s => Fuu p s (U C s)) (F p) (ray (level C b)) z

theorem attach {p : Params} {C : Orbit} {b : ℝ} (h : marked (normalField p) 0 C) (hb : b < 0) :
    U C (slope b) = ray (level C b) (slope b) := by
  rw [ray,level,Upper.U_eq h hb,slope]; field_simp [hb.ne]

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ}
namespace Right
variable (h : Right p C b)
include h

theorem outputs : ∃ z : ℕ → ℝ → ℝ, ∀ᶠ i in atTop, Output (p i) (C i) (b i) (z i) := by
  apply select_tail
  filter_upwards [h.bounded,h.signal.1.eventually_const_lt zero_lt_one] with i hi hj
  have hb := hi.1.2.trans_lt (by norm_num : (-1:ℝ) < 0)
  have hs : -64 < slope (b i) := (by norm_num : (-64:ℝ) < 0).trans
    (neg_pos.mpr (inv_lt_zero.mpr hb))
  obtain ⟨z,hz⟩ := (graph_U (h.seq.orbit i)).leave hs.ne' (by unfold C2 ray; fun_prop)
    (attach (h.seq.orbit i) hb) hj.ne'
  exact ⟨z,(hz.resolve_left fun h => hs.not_gt h.1).2⟩

theorem jets {η : ℝ} (he : 0 < η) :
    ∀ᶠ i in atTop, ∀ s ∈ uIcc (slope (b i)) (-64),
      |Fu (p i) s (U (C i) s) + 1| ≤ η ∧ |Fuu (p i) s (U (C i) s)| ≤ η := by
  apply uniform_jets (K := 64) (Upper.pack_limit h.seq) h.height (by norm_num : (0:ℝ)<1/2) _ he
  filter_upwards [h.bounded,h.slope_lim.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    h.slope_lim.eventually_lt_const (by norm_num : (1:ℝ) < 2),
    h.signal.1.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    h.height.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi hs hl hj hw
  simp only [comp_apply] at hs hl
  have ha := h.pos i
  have hc := h.seq.orbit i
  have h₀ := attach hc (hi.1.2.trans_lt (by norm_num))
  rw [departure,ray_d,← h₀] at hj
  have hh : F (p i) (slope (b i)) (U (C i) (slope (b i))) < 0 := by linarith only [hj,hw]
  refine ⟨ha,hi.2,?_⟩
  intro s hu
  rw [uIcc_of_ge (by linarith only [hs] : (-64:ℝ) ≤ slope (b i))] at hu
  refine ⟨abs_le.mpr ⟨hu.1,hu.2.trans (hl.le.trans (by norm_num))⟩,?_⟩
  rw [abs_of_pos (pos_U hc.2 _)]
  have hm := (upper hc) (slope (b i)) s
  have hn := mul_nonneg_of_nonpos_of_nonpos hh.le (sub_nonpos.mpr hu.2)
  rw [ray] at h₀
  linarith only [hm,hn,h₀,mul_le_mul_of_nonneg_left hs.le ha.le]

end Right

end DH5.Finite
end
