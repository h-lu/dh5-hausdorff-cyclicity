module

public import Solution.WindowTest

/-! ### Choosing five interior angles without endpoint assumptions -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

def node (i : Fin 5) : ℝ := ((i.val:ℝ)+1)/6

theorem node_mem (i : Fin 5) : node i ∈ Ioo (0:ℝ) 1 := by
  have hi : (i.val:ℝ) < 5 := by exact_mod_cast i.isLt
  rw [node]
  exact ⟨by positivity,by linarith⟩

theorem node_ne {i j : Fin 5} (h : i ≠ j) : node i-node j ≠ 0 := by
  intro he
  unfold node at he
  have hi : (i.val:ℝ) = j.val := by linarith only [he]
  exact h (Fin.ext (by exact_mod_cast hi))

def span (I : Set ℝ) := sSup I-sInf I
def pick (I : Set ℝ) (i : Fin 5) := sInf I+node i*span I

variable {I : Set ℝ} {η : ℝ}

theorem contains (hc : I.OrdConnected) (hn : I.Nonempty) (hw : sInf I < sSup I)
    (hb : ∀ β ∈ I, |β| < η) : span I ≤ 2*η ∧ ∀ i, pick I i ∈ I := by
  have hlo : ∀ x ∈ I, -η ≤ x := fun x h => (abs_lt.mp (hb x h)).1.le
  have hhi : ∀ x ∈ I, x ≤ η := fun x h => (abs_lt.mp (hb x h)).2.le
  constructor
  · unfold span; linarith only [csSup_le hn hhi,le_csInf hn hlo]
  intro i
  have hp : 0 < span I := sub_pos.mpr hw
  have hh : sInf I < pick I i := lt_add_of_pos_right _ (mul_pos (node_mem i).1 hp)
  have ht : pick I i < sSup I := by
    have h := mul_lt_of_lt_one_left hp (node_mem i).2
    unfold pick span at *
    linarith only [h]
  obtain ⟨a,ha,h₁⟩ := (csInf_lt_iff ⟨_,hlo⟩ hn).mp hh
  obtain ⟨b,hb,h₂⟩ := (lt_csSup_iff ⟨_,hhi⟩ hn).mp ht
  exact hc.out ha hb ⟨h₁.le,h₂.le⟩

theorem tan_gap {a b d : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝[>] 0)) (h : ∀ n, a n-b n = c*d n) :
    ¬ Tiny (seq d) (tangent a-tangent b) := by
  have hp : ∀ᶠ n in atTop, 0 < d n := (tendsto_nhdsWithin_iff.mp hd).2
  have h₀ : Tendsto (fun n => a n-b n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using! ha.sub hb,?_⟩
    exact hp.mono fun i hi => (h i).symm ▸ mul_ne_zero hc hi.ne'
  have h₁ : Tendsto (fun n => Real.cos (a n)) atTop (𝓝 1) := by
    simpa using! Real.continuous_cos.continuousAt.tendsto.comp ha
  have h₂ : Tendsto (fun n => Real.cos (b n)) atTop (𝓝 1) := by
    simpa using! Real.continuous_cos.continuousAt.tendsto.comp hb
  have hs := ((Real.tendsto_sin_div_nhdsNE_zero.comp h₀).const_mul c).div
    (h₁.mul h₂) (by norm_num)
  rw [mul_one,mul_one,div_one] at hs
  have hh : Lim ((tangent a-tangent b)/seq d) c := by
    apply seq_lim (f := fun i => (Real.sin (a i)/Real.cos (a i)-
      Real.sin (b i)/Real.cos (b i))/d i)
    apply hs.congr'
    filter_upwards [hp,h₁.eventually_ne one_ne_zero,h₂.eventually_ne one_ne_zero]
      with i hi hj hk
    dsimp only [Function.comp_apply,Pi.mul_apply,Pi.div_apply]
    rw [Real.sin_sub,h i]
    field_simp
  exact fun ht => hc (hh.unique ht)

end DH5.Window
end
