module

public import Solution.BottomPassage
public import Solution.Confinement

/-! ### A compact region free of simultaneous stops -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom

structure Gate (p : Params) : Prop where
  eps : 0 < p.ε
  eps_le : p.ε ≤ 1/16
  bound : size p ≤ a^2/4
  gpos : ∀ t ∈ Icc (-a) a, 0 < g p t
  guide : ∀ t ∈ Icc (-a) a, ∃ y, 0 < y ∧ 0 < speed p t y ∧ 0 ≤ f p t y

def Box (p : Params) (t w : ℝ) :=
  w ∈ Icc (1/2:ℝ) (3/2) ∧ 0 ≤ f p t w ∧ f p t w ≤ 2 * speed p t w

def region (p : Params) := {z : Point | z.1 ∈ Icc (-a) a ∧ Box p z.1 z.2}

variable {p : Params} {C : Orbit} {t w : ℝ}

theorem gate {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0) :
    ∀ᶠ i in atTop, Gate (p i) := by
  filter_upwards [small h,h.norm.2.1.eventually_lt_const (by norm_num : (0:ℝ) < 1/16)]
    with i hi he
  refine ⟨hi.eps,he.le,hi.size_le,fun _ ht => hi.toStrip.g_pos ht,fun t ht =>
    ⟨_,pos hi.orbit.2 t,speed_pos hi.orbit t,?_⟩⟩
  have hf := (hi.bounds t ht).2.1
  rw [F,lt_div_iff₀ (speed_pos hi.orbit t),zero_mul] at hf
  exact hf.le

theorem in_box (h : Strip p C) (ht : t ∈ Icc (-a) a) : Box p t (W C t) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h.bounds _ ht
  rw [F,lt_div_iff₀ (speed_pos h.orbit t),zero_mul] at h₃
  rw [F,div_lt_iff₀ (speed_pos h.orbit t)] at h₄
  exact ⟨⟨by linarith,by linarith⟩,h₃.le,h₄.le⟩

theorem Box.pos (h : Box p t w) : 0 < w := by linarith only [h.1.1]

theorem Box.speed (h : Box p t w) (hp : Gate p) (ht : t ∈ Icc (-a) a) :
    0 < Bottom.speed p t w := by
  by_contra! hs
  have hf : f p t w = 0 := le_antisymm (by linarith only [h.2.2,hs]) h.2.1
  obtain ⟨y,hy,he,hg⟩ := hp.guide t ht
  have hyw : y ≤ w := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-t by have := ht.2; norm_num [a] at this; linarith)
    unfold f at hf hg
    linarith only [hf,hg]
  have hh := div_le_div_of_nonneg_left (hp.gpos t ht).le hy hyw
  unfold Bottom.speed at he hs
  linarith only [hh,hs,he]

theorem region_compact (p : Params) : IsCompact (region p) := by
  let K := Icc (-a) a ×ˢ Icc (1/2:ℝ) (3/2)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun z : Point => f p z.1 z.2) K := by unfold f; fun_prop
  have hs : ContinuousOn (fun z : Point => 2 * speed p z.1 z.2) K := by
    have hn : ∀ z ∈ K, z.2 ≠ 0 := fun z hz => (lt_of_lt_of_le (by norm_num) hz.2.1).ne'
    unfold speed g
    fun_prop
  have h₁ := hk.isClosed.isClosed_le (continuousOn_const (c := (0:ℝ))) hc
  have h₂ := hk.isClosed.isClosed_le hc hs
  have he : region p = {z : Point | z ∈ K ∧ 0 ≤ f p z.1 z.2} ∩
      {z : Point | z ∈ K ∧ f p z.1 z.2 ≤ 2 * speed p z.1 z.2} := by
    ext z; simp only [region,Box,K,mem_ofPred_eq,mem_inter_iff,mem_prod]; tauto
  rw [he]
  exact hk.of_isClosed_subset (h₁.inter h₂) (fun _ hz => hz.1.1)

theorem F_smooth {z : Point} (hw : 0 < z.2) (hs : 0 < speed p z.1 z.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry (F p)) z := by
  have hn := hw.ne'
  refine ContDiffAt.div (f := fun z : Point => f p z.1 z.2) (g := fun z : Point => speed p z.1 z.2) ?_ ?_ hs.ne'
  · unfold f; fun_prop
  unfold speed g; fun_prop

theorem nice (hp : Gate p) : ∀ z ∈ region p, DRR.Scalar.Nice (F p) z := by
  intro z hz
  exact (F_smooth hz.2.pos (hz.2.speed hp hz.1)).of_le
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))

theorem fast_bound (hp : Gate p) (ht : t ∈ Icc (-a) a) (hw : 0 < w) :
    speed p t w ≤ 1/128 := by
  have hk := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) 2
  rw [sq_abs] at hk
  norm_num [a] at hk
  unfold speed
  linarith only [hk,pow_le_pow_left₀ hp.eps.le hp.eps_le 2,div_pos (hp.gpos t ht) hw]

theorem f_bound (p : Params) (ht : |t| ≤ 1) (w : ℝ) :
    |f p t w - (1-(1-t)*w)| ≤ size p := by
  rw [show f p t w - (1-(1-t)*w) = p.a₂-p.a₁*t+p.a₀*t^2 by unfold f; ring]
  have h₁ := mul_le_of_le_one_right (abs_nonneg p.a₁) ht
  have h₂ := mul_le_of_le_one_right (abs_nonneg p.a₀) (pow_le_one₀ (abs_nonneg _) ht (n := 2))
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_left (abs_sub _ _) _)
  simp only [abs_mul,abs_pow,size]
  linarith only [h₁,h₂,abs_nonneg p.δ]

theorem Box.strict (h : Box p t w) (hp : Gate p) (ht : t ∈ Icc (-a) a) :
    w ∈ Ioo (3/4:ℝ) (5/4) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (f_bound p ((abs_le.mpr ht).trans (by norm_num [a])) w)
  have hw := h.pos
  have hf := fast_bound hp ht hw
  have hs := hp.bound
  norm_num [a] at hs ht
  have hu := mul_le_mul_of_nonneg_right ht.2 hw.le
  have hl := mul_le_mul_of_nonneg_right ht.1 hw.le
  constructor <;> linarith only [hu,hl,h₁,h₂,hf,hs,h.2.1,h.2.2]

end DH5.Bottom
end
