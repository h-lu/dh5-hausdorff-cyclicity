module

public import Solution.CrossJet

/-! ### A section approaching the right endpoint slowly -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Finite

open Chart

def slope (b : ℝ) := -b⁻¹
def ray (a s : ℝ) := a*s
def level (C : Orbit) (b : ℝ) := Upper.W C b

variable {p : ℕ → Params} {C : ℕ → Orbit} {b : ℕ → ℝ}

structure Right (p : ℕ → Params) (C : ℕ → Orbit) (b : ℕ → ℝ) : Prop where
  seq : Sequence p C 0
  limit : Tendsto b atTop (𝓝 (-1))
  bounded : ∀ᶠ i in atTop, b i ∈ Icc (-2:ℝ) (-1) ∧ Bottom.size (p i) ≤ level (C i) (b i)^4

theorem choose (h : Sequence p C 0) : ∃ b, Right p C b := by
  let a i := max (Upper.W (C i) (-1)) (Real.sqrt (Real.sqrt (Bottom.size (p i))))
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a,Real.sqrt_zero,max_self] using!
      (Upper.height_limit h (b := fun _ => -1) tendsto_const_nhds).max (Bottom.size_zero h).sqrt.sqrt
  have hw : Tendsto (fun i => Upper.W (C i) (-2)) atTop (𝓝 1) := by
    have hu := Infinity.right_limit h (s := fun _ => -(-2:ℝ)⁻¹) tendsto_const_nhds
    have hl := hu.const_mul (-(-2:ℝ))
    norm_num at hl
    exact hl.congr' (Eventually.of_forall fun i => by
      dsimp only; rw [Upper.U_eq (h.orbit i) (by norm_num : (-2:ℝ)<0)]; norm_num)
  have hb : ∀ᶠ i in atTop, ∃ r ∈ Icc (-2:ℝ) (-1), Upper.W (C i) r = a i := by
    filter_upwards [ha.eventually_lt hw zero_lt_one] with i hi
    exact intermediate_value_Icc' (by norm_num : (-2:ℝ) ≤ -1)
      (Upper.envelope (h.orbit i)).continuous.continuousOn ⟨le_max_left _ _,hi.le⟩
  obtain ⟨b,hb⟩ := select_tail hb
  refine ⟨b,h,?_,?_⟩
  · have hv : Tendsto (fun i => Upper.W (C i) (b i)) atTop (𝓝 0) :=
      ha.congr' (hb.mono fun _ hi => hi.2.symm)
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro l hl
    obtain ⟨r,hr⟩ := finite_limit (f := b) (K := 2) ((hb.filter_mono hl).mono fun _ hi =>
      abs_le.mpr ⟨hi.1.1,hi.1.2.trans (by norm_num)⟩)
    have hr' : r ≤ -1 := le_of_tendsto hr ((hb.filter_mono hl).mono fun _ hi => hi.1.2)
    have hn := hr'.trans_lt (by norm_num : (-1:ℝ) < 0)
    obtain ⟨u,v,hf⟩ := select_profile h (Or.inl rfl) hl
    have hu := hf.lim_U (hr.inv₀ hn.ne).neg
    have he := tendsto_nhds_unique_of_eventuallyEq (hr.neg.mul hu) (hv.mono_left hl)
      ((hb.filter_mono hl).mono fun i hi =>
        (Upper.U_eq (h.orbit i) (hi.1.2.trans_lt (by norm_num))).symm)
    rw [hf.zero_right (hf.zero_barrier h hl _).1] at he
    have hh := (le_max_left (1 - -r⁻¹) (0:ℝ)).trans_eq
      ((mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hn.ne))
    have hs : 1 ≤ (-r)⁻¹ := by rw [inv_neg]; linarith only [hh]
    rw [le_inv_comm₀ one_pos (neg_pos.mpr hn),inv_one] at hs
    rwa [show (-1:ℝ) = r by linarith only [hr',hs]]
  filter_upwards [hb] with i hi
  refine ⟨hi.1,?_⟩
  rw [level,hi.2]
  have hp := Bottom.size_nonneg (p i)
  apply le_trans _ (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 4)
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hp]

end DH5.Finite
end
