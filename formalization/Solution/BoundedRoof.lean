module

public import Solution.PortLoss
public import Solution.VerticalRoof

/-! ### Uniform bounds as the right launch section varies -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane
variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}

theorem ports_fixed (e : Along P Ω r) (hl : ↑l ≤ (atTop : Filter ℕ)) (hM : 1000000 ≤ M)
    (hr : Tendsto (width P r Ω 1 M) l (𝓝 R)) :
    ∃ δ > 0, ∀ D : ℝ, ∃ N S, D ≤ N ∧ Port l P r Ω N S ∧ N⁻¹ ≤ δ ∧
      ∀ᶠ i in l, m (finish P r Ω N i) ≤ 1-40*δ := by
  have hm : 4 ≤ M := by linarith only [hM]
  obtain ⟨hp,hv⟩ := e.right_speed hl hm hr
  let δ := (1-m (Real.log R))/80
  have hδ : 0 < δ := by
    unfold δ
    have ht : m (Real.log R) < 1 := by
      rw [m_eq,Real.exp_log hp,div_lt_iff₀ (by positivity)]; linarith
    positivity
  refine ⟨δ,hδ,fun D => ?_⟩
  obtain ⟨N,S,hn,hs⟩ := ports e hl hM hr (max D (max M δ⁻¹))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  refine ⟨N,S,h₁,hs,inv_le_of_inv_le₀ hδ h₄,?_⟩
  have hw : S ≤ R := le_of_tendsto_of_tendsto hs.limit hr (by
    filter_upwards [hv,e.simple.filter_mono hl] with i hi hj
    exact ordered_size hj (e.seq.orbit i) (by linarith only [hm]) h₃ hi)
  have hx : m (Real.log S) ≤ m (Real.log R) := by
    rw [m_eq,m_eq,Real.exp_log hs.pos,Real.exp_log hp,
      div_le_div_iff₀ (add_pos one_pos hs.pos) (add_pos one_pos hp)]
    linarith
  exact hs.mlim.eventually_le_const (by unfold δ at *; linarith)

variable {δ : ℝ}

theorem constant_roof (s : Core.Series l P r Ω b A H Z k) (e : Port l P r Ω M R)
    (h : Core.Regular b A H) (hd : M⁻¹ ≤ δ)
    (hr : ∀ᶠ i in l, m (finish P r Ω M i) ≤ 1-40*δ) :
    ∃ a : ℕ → ℝ, Ready l P r Ω (fun i => base (P i) (r i) M⁻¹ (a i)) ∧
      (∀ᶠ i in l, a i < finish P r Ω M i) ∧
      ∃ B ≥ 1, ∀ᶠ i in l, ∃ g,
        Roof (P i) (r i) (Ω i) M (base (P i) (r i) M⁻¹) (a i) g ∧
        0 < deriv g (a i) ∧ deriv g (a i) ≤ 1-δ/2 ∧
        (finish P r Ω M i-a i)*(-3)-B ≤ Real.log (deriv g (a i)) ∧ |bend g (a i)| ≤ B := by
  obtain ⟨a,ha,hh,ht⟩ := constant_start s e h e.α le_rfl
  have hx := ha.actual ((ht.eventually_lt_const (show 0 < tol M⁻¹ by
    have := e.α; unfold tol; positivity)).mono fun _ hi => hi.le)
  have hp := e.α.trans_le hd
  obtain ⟨L,hl,he⟩ := e.end_control a hx
  have hL := zero_lt_one.trans_le hl
  let B := max 1 (max (1+allowance L M⁻¹) (Real.log (10*L)))
  refine ⟨a,ready ha hh ht,ha.launch.mono fun _ hi => hi.1,B,le_max_left _ _,?_⟩
  filter_upwards [hx,he,e.join (half_pos hp),hh,hr] with i hi hj hf ho hm
  obtain ⟨τ,hτ,hy,hlb,hub,hb⟩ := constant_fixed hi hj hd hm ho
  let g := rise P r M i
  let y := finish P r Ω M i
  let x := a i
  have hn : 0 < deriv τ x := lt_of_lt_of_le (by positivity) hlb
  obtain ⟨hg,hg',hg''⟩ := Roof.pre (show Roof (P i) (r i) (Ω i) M
    (sloped (P i) (r i) M⁻¹) (τ x) g by rw [hy]; exact hf.1) hτ hn.ne'
  rw [hy] at hg' hg''
  have hu := hf.2.1
  have hs : 0 < deriv g y := lt_of_lt_of_le (by norm_num) hu
  refine ⟨g ∘ τ,hg,?_,?_,?_,?_⟩
  · rw [hg']; exact mul_pos hs hn
  · rw [hg']
    linarith only [mul_le_mul hf.2.2.1 hub hn.le (by positivity),sq_nonneg δ]
  · rw [hg']
    have hv : Real.exp ((y-x)*(-3))/(10*L) ≤ deriv g y * deriv τ x := by
      apply le_trans _ (mul_le_mul hu hlb (by positivity) hs.le)
      exact le_of_eq (by ring)
    have hv' := Real.log_le_log (by positivity) hv
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity),Real.log_exp] at hv'
    exact le_trans (sub_le_sub_left (le_max_of_le_right (le_max_right _ _) :
      Real.log (10*L) ≤ B) _) hv'
  rw [hg'']
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hn]
  apply le_max_of_le_right
  apply le_max_of_le_left
  exact add_le_add ((mul_le_mul hf.2.2.2 (hub.trans (sub_le_self _ hp.le)) hn.le
    zero_le_one).trans_eq (one_mul _)) hb

end DH5.Line.Outward
end
