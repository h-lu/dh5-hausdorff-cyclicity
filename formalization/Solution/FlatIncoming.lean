module

public import Solution.Incoming

/-! ### Fixed cuts in the rescaled horizontal coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Infinity
open Chart

theorem backward_mono {p : Params} {C : Orbit} (h : marked (normalField p) 0 C)
    (hd : 0 ≤ p.δ) : MonotoneOn (fun s => V C (-s)) (Ici (0:ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · have := (lower h).continuous; fun_prop
  · exact fun t _ => (backward_deriv h t).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(backward_deriv h t).deriv]
  exact (pos_of_mul_pos_left ((mul_nonneg (show 0 ≤ t from interior_subset ht)
    (pos_V h.2 _).le).trans_lt (slow h (interior_subset ht) hd)) (backward_pos h _).le).le

variable {p : ℕ → Params} {C : ℕ → Orbit} (h : Sequence p C 0)
include h

theorem mu_positive : ∀ᶠ i in atTop, 0 < μ (p i) :=
  (incoming h (show (0:ℝ) < 1/8 by norm_num) le_rfl).mono fun _ hi => hi.mu_pos

theorem flat {K : ℝ} (hk : 0 ≤ K) (N : ℕ) :
    Tendsto (fun i => V (C i) (-(K*μ (p i)))/μ (p i)^N) atTop (𝓝 0) := by
  let η := 1/(8*((N:ℝ)+1))
  have he : 0 < η := by unfold η; positivity
  have hs : η ≤ 1/8 := by
    unfold η; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hN : 3*η*N ≤ 1 := by
    unfold η
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  let R := max K (4/η)
  have hr : 0 < R := lt_max_of_lt_right (by positivity)
  have hr' : K ≤ R := le_max_left _ _
  have hR : 1 ≤ η/4*R := by
    have ha : 4/η ≤ R := le_max_right _ _
    rw [div_le_iff₀ he] at ha
    linarith only [ha]
  have hv := negative_limit h (s := fun _ => -1) tendsto_const_nhds (by norm_num)
  have hl := hv.mul_const (R^N)
  rw [zero_mul] at hl
  have hu := (mu_limit h).const_mul R
  rw [mul_zero] at hu
  apply squeeze_zero' _ _ hl
  · filter_upwards [mu_positive h] with i hi
    exact div_nonneg (pos_V (h.orbit i).2 _).le (by positivity)
  filter_upwards [incoming h he hs,hu.eventually_lt_const one_pos] with i hi h'
  have hμ := hi.mu_pos
  have hh : μ (p i) ≤ η/4*(R*μ (p i)) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hμ.le hR
  have hm := backward_mono hi.orbit hi.delta.le
    (show K*μ (p i) ∈ Ici (0:ℝ) from mul_nonneg hk hμ.le)
    (show R*μ (p i) ∈ Ici (0:ℝ) from mul_nonneg hr.le hμ.le)
    (mul_le_mul_of_nonneg_right hr' hμ.le)
  have hb := hi.power ⟨by positivity,h'.le⟩ hh hN
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
  exact hm.trans hb

theorem sign_scaled {l : Ultrafilter ℕ} (hl : ↑l ≤ (atTop : Filter ℕ))
    {a b : ℝ} (ha : Tendsto (fun i => (p i).a₀/μ (p i)^2) l (𝓝 a))
    (hb : Tendsto (fun i => (p i).a₁/μ (p i)) l (𝓝 b)) :
    a ≤ 0 ∧ 0 ≤ b ∧ (b = 0 → a = -1) := by
  have hmax : max |b| |a| = 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq (hb.abs.max ha.abs) tendsto_const_nhds
    filter_upwards [(mu_positive h).filter_mono hl] with i hi
    simp only [abs_div,abs_pow,abs_of_pos hi]
    apply le_antisymm
    · rw [max_le_iff,div_le_iff₀ hi,div_le_iff₀ (sq_pos_of_pos hi),one_mul,one_mul]
      exact ⟨a₁ _,a₀ _⟩
    unfold μ at *
    rcases le_total |(p i).a₁| (Real.sqrt |(p i).a₀|) with hle|hle
    · rw [max_eq_right hle] at *
      apply le_max_of_le_right
      rw [le_div_iff₀ (sq_pos_of_pos hi),one_mul,Real.sq_sqrt (abs_nonneg _)]
    rw [max_eq_left hle] at *
    apply le_max_of_le_left
    rw [le_div_iff₀ hi,one_mul]
  have hi (K : ℝ) (hk : 0 ≤ K) : a-b*K ≤ 0 := by
    have hv := (flat h hk 2).mono_left hl
    have hu := (mu_limit h).mono_left hl
    have he := h.norm.2.1.mono_left hl
    obtain ⟨_,hc,hd⟩ := h.limit (Or.inl rfl)
    have hs := hu.const_mul (-K)
    have hm := ((he.pow 2).mul (hs.pow 2)).const_add 1
    have hh := (ha.sub (hb.mul_const K)).add ((hc.mono_left hl).mul_const (K^2))
    have hq := hh.sub (((hd.mono_left hl).mul hu).mul_const (K^3))
    simp only [mul_zero,zero_mul,add_zero,sub_zero] at hq
    have hz := hm.mul hv
    rw [mul_zero] at hz
    apply le_of_tendsto_of_tendsto hq hz
    filter_upwards [(mu_positive h).filter_mono hl] with i hμ
    have hne := backward_pos (h.orbit i) (-(K*μ (p i)))
    rw [neg_mul]
    change _ ≤ M _ _ * _
    rw [mul_comm K] at hne
    field_simp
    unfold M G at *
    linarith only [hne]
  have h₀ := hi 0 le_rfl
  rw [mul_zero,sub_zero] at h₀
  refine ⟨h₀,?_,fun he => ?_⟩
  · by_contra! hn
    have hh := hi ((a-1)/b) (div_nonneg_of_nonpos (by linarith) hn.le)
    rw [mul_div_cancel₀ _ hn.ne] at hh
    linarith
  rw [he,abs_zero,max_eq_right (abs_nonneg _),abs_of_nonpos h₀] at hmax
  linarith only [hmax]

end DH5.Infinity
end
