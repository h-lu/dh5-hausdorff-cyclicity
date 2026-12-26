module

public import Solution.BottomJet

/-! ### Uniform lower passage bounds and convergence to the limiting output -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem all_ultra {ι : Type*} {l : Filter ι} {p : ι → Prop}
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l → ∀ᶠ i in u, p i) : ∀ᶠ i in l, p i := by
  by_contra hn
  have : (l ⊓ 𝓟 {i | ¬ p i}).NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  let u := Ultrafilter.of (l ⊓ 𝓟 {i | ¬ p i})
  have hm : ∀ᶠ i in u, ¬ p i := le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  exact (hm.and (h u ((Ultrafilter.of_le _).trans inf_le_left))).exists.elim fun _ hi => hi.1 hi.2

theorem small_exp {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {k : ℝ}
    (he : Tendsto ε l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < ε i) (hk : 0 < k) :
    Tendsto (fun i => Real.exp (-k/ε i)) l (𝓝 0) := by
  have ht : Tendsto ε l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨he,hp⟩
  have hh := (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop hk
  have hn := tendsto_neg_atTop_atBot.comp hh
  apply Real.tendsto_exp_atBot.comp
  simpa only [neg_div,div_eq_mul_inv,neg_mul,comp_def] using! hn

namespace Bottom

def factor (p : Params) := Real.exp (2/a)*Real.exp (-Real.pi/p.ε)

theorem uniform {p : Params} (hp : Gate p) {x : ℝ} (hx : x ∈ inputs) :
    ContDiffAt ℝ 3 (T p) x ∧ 0 < _root_.deriv (T p) x ∧
      _root_.deriv (T p) x ≤ factor p ∧
      iteratedDeriv 2 (T p) x / _root_.deriv (T p) x ∈ Icc (0:ℝ) (96*(2/a^2)*size p) := by
  obtain ⟨φ,h⟩ := crossing hp hx
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,h.germ.deriv.deriv_eq,h.germ.deriv_eq]
  exact ⟨(h.transition right_mem_uIcc).congr_of_eventuallyEq h.germ,
    h.pos hp right_mem_uIcc,h.upper hp,h.distortion hp hx⟩

theorem difference {p : Params} (hp : Gate p) {x y : ℝ} (hx : x ∈ inputs) (hy : y ∈ inputs) :
    |T p y - T p x| ≤ factor p * |y-x| := by
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le _ _ (convex_Ioo _ _) hx hy
  · intro z hz; exact (uniform hp hz).1.differentiableAt (by norm_num)
  intro z hz
  obtain ⟨_,hd,he,_⟩ := uniform hp hz
  rwa [Real.norm_eq_abs,abs_of_pos hd]

variable {p : ℕ → Params} {C : ℕ → Orbit}

theorem entry (h : Sequence p C 0) :
    ∀ᶠ i in atTop, W (C i) (-a) ∈ inputs := by
  apply all_ultra
  intro l hl
  obtain ⟨u,v,hg⟩ := Chart.select_profile h (Or.inl rfl) hl
  obtain ⟨r,hr,hv⟩ := hg.left_shape (fun s => (hg.zero_barrier h hl s).2)
  have hw : Tendsto (fun i => W (C i) (-a)) l (𝓝 (a*v a⁻¹)) := by
    apply ((hg.left _).const_mul _).congr'
    filter_upwards with i
    rw [V_eq (h.orbit i) (neg_neg_of_pos a_pos),inv_neg,neg_neg,neg_neg]
  rw [hv] at hw
  exact hw.eventually (isOpen_Ioo.mem_nhds (limit_input hr))

theorem factor_zero (h : Sequence p C 0) : Tendsto (fun i => factor (p i)) atTop (𝓝 0) := by
  have he := small_exp h.norm.2.1 (Eventually.of_forall h.norm.1) Real.pi_pos
  simpa only [mul_zero] using! he.const_mul (Real.exp (2/a))

theorem output (h : Sequence p C 0) {x : ℕ → ℝ} (hx : ∀ᶠ i in atTop, x i ∈ inputs) :
    Tendsto (fun i => T (p i) (x i)) atTop (𝓝 (1+a)) := by
  apply tendsto_sum_zero (at_right h a_pos)
  apply abs_bound_zero (factor_zero h)
  filter_upwards [entry h,hx,gate h] with i hi hj hk
  rw [← marked_T (h.orbit i)]
  refine (difference hk hi hj).trans (mul_le_of_le_one_right ?_ ?_)
  · unfold factor; positivity
  norm_num [inputs,a] at hi hj ⊢
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]

end Bottom
end DH5
end
