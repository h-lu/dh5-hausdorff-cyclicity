/- From the author-owned CrossBHalf/PeriodicGlue.lean. Provenance and file digest in REUSE.md. -/
module

public import I41.Common.Flow

@[expose] public section

noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
open Set Filter Topology
namespace I41

lemma periodicize_closed_curve
    {X : QuadField} {u : ℝ → ℝ × ℝ} {T : ℝ}
    (hT : 0 < T)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt u (X.eval (u t)) (Set.Icc 0 T) t)
    (hclose : u T = u 0) :
    ∃ γ : ℝ → ℝ × ℝ,
      (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
      (∀ t, γ (t + T) = γ t) ∧
      Set.range γ = u '' Set.Icc 0 T ∧
      γ 0 = u 0 := by
  let γ : ℝ → ℝ × ℝ := fun t => u (Int.fract (t / T) * T)
  have hTne : T ≠ 0 := ne_of_gt hT
  have harg_mem : ∀ t : ℝ, Int.fract (t / T) * T ∈ Set.Icc (0 : ℝ) T := by
    intro t
    constructor
    · exact mul_nonneg (Int.fract_nonneg _) hT.le
    · simpa only [mul_one, one_mul] using (mul_lt_mul_of_pos_right (Int.fract_lt_one (t / T)) hT).le
  have hγ_periodic : ∀ t : ℝ, γ (t + T) = γ t := by
    intro t
    dsimp [γ]
    congr 1
    have hdiv : (t + T) / T = t / T + 1 := by field_simp
    rw [hdiv, Int.fract_add_one]
  have hγ_range : Set.range γ = u '' Set.Icc 0 T := by
    apply Set.Subset.antisymm
    · rintro z ⟨t, rfl⟩
      exact ⟨Int.fract (t / T) * T, harg_mem t, rfl⟩
    · rintro z ⟨r, hr, rfl⟩
      by_cases hlt : r < T
      · refine ⟨r, ?_⟩
        dsimp [γ]
        have hfloor : ⌊r / T⌋ = (0 : ℤ) := by
          apply Int.floor_eq_on_Ico 0
          simpa only [Set.mem_Ico, Int.cast_zero, Int.cast_one, zero_add] using
            (show 0 ≤ r / T ∧ r / T < 1 from
              ⟨div_nonneg hr.1 hT.le, (div_lt_iff₀ hT).2 (by linarith)⟩)
        change u (Int.fract (r / T) * T) = u r
        rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
        congr 1
        field_simp
        simp
      · have hr_eq : r = T := le_antisymm hr.2 (not_lt.1 hlt)
        subst r
        refine ⟨0, ?_⟩
        dsimp [γ]
        simp [Int.fract, hclose]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (X.eval (γ t)) t := by
    intro t
    by_cases hni : t / T ≠ (⌊t / T⌋ : ℝ)
    · let n : ℤ := ⌊t / T⌋
      have hnlo : (n : ℝ) < t / T := by
        dsimp [n]
        exact lt_of_le_of_ne (Int.floor_le _) (Ne.symm hni)
      have hnhi : t / T < (n : ℝ) + 1 := by
        dsimp [n]
        exact Int.lt_floor_add_one _
      have hmem : (fun r : ℝ => r / T) ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) ∈ 𝓝 t := by
        apply (continuousAt_id.div continuousAt_const hTne).preimage_mem_nhds
        exact Ico_mem_nhds hnlo hnhi
      have harg_eq : Int.fract (t / T) * T = t - (n : ℝ) * T := by
        change (t / T - (n : ℝ)) * T = t - (n : ℝ) * T
        field_simp
      have hnonneg : 0 < t - (n : ℝ) * T := by
        apply sub_pos.mpr
        have h := (lt_div_iff₀ hT).1 hnlo
        simpa [n] using h
      have hltT : t - (n : ℝ) * T < T := by
        apply (sub_lt_iff_lt_add).2
        rw [add_comm]
        have h := (div_lt_iff₀ hT).1 hnhi
        change t < (n : ℝ) * T + T
        calc
          t < ((n : ℝ) + 1) * T := h
          _ = (n : ℝ) * T + T := by ring
      have harg_mem : t - (n : ℝ) * T ∈ Set.Icc (0 : ℝ) T := ⟨hnonneg.le, hltT.le⟩
      have harg_nhds : Set.Icc (0 : ℝ) T ∈ 𝓝 (t - (n : ℝ) * T) :=
        Icc_mem_nhds hnonneg hltT
      have hu_at : HasDerivAt u (X.eval (u (t - (n : ℝ) * T))) (t - (n : ℝ) * T) :=
        (hu (t - (n : ℝ) * T) harg_mem).hasDerivAt harg_nhds
      have hinner : HasDerivAt (fun r : ℝ => r - (n : ℝ) * T) 1 t := by
        simpa only [id_eq] using (hasDerivAt_id t).sub_const ((n : ℝ) * T)
      have hbranch := hu_at.scomp t hinner
      have hevent : γ =ᶠ[𝓝 t] (fun r => u (r - (n : ℝ) * T)) := by
        filter_upwards [hmem] with r hr
        have hfloor : ⌊r / T⌋ = n := Int.floor_eq_on_Ico n _ hr
        change u (Int.fract (r / T) * T) = u (r - (n : ℝ) * T)
        rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
        congr 1
        field_simp
      have hbranch' : HasDerivAt (fun r => u (r - (n : ℝ) * T))
          (X.eval (u (t - (n : ℝ) * T))) t := by
        simpa only [Function.comp_def, one_smul] using hbranch
      have hγ_t_eq : γ t = u (t - (n : ℝ) * T) := by
        dsimp [γ]
        rw [harg_eq]
      rw [hγ_t_eq]
      exact hbranch'.congr_of_eventuallyEq hevent
    · let n : ℤ := ⌊t / T⌋
      have hn_eq : t / T = (n : ℝ) := by
        dsimp [n] at hni ⊢
        exact not_not.mp hni
      have ht_eq : t = (n : ℝ) * T := (div_eq_iff hTne).1 hn_eq
      have hγ_t : γ t = u 0 := by
        dsimp [γ]
        rw [hn_eq]
        rw [show Int.fract (n : ℝ) = 0 by simp]
        simp
      have hleft_inner : HasDerivWithinAt
          (fun r : ℝ => r - ((n : ℝ) - 1) * T) 1 (Set.Icc (t - T / 2) t) t := by
        simpa only [id_eq] using (hasDerivWithinAt_id t (Set.Icc (t - T / 2) t)).sub_const (((n : ℝ) - 1) * T)
      have hleft_arg : t - ((n : ℝ) - 1) * T = T := by
        rw [← hn_eq]
        field_simp
        ring
      have hleft_maps : Set.MapsTo (fun r : ℝ => r - ((n : ℝ) - 1) * T)
          (Set.Icc (t - T / 2) t) (Set.Icc 0 T) := by
        intro r hr
        have hlow : (n : ℝ) - 1 ≤ r / T := by
          apply (le_div_iff₀ hT).2
          linarith [hr.1, ht_eq, hT]
        have hhigh : r / T ≤ (n : ℝ) := by
          apply (div_le_iff₀ hT).2
          linarith [hr.2, ht_eq]
        have hlo := (le_div_iff₀ hT).1 hlow
        have hhi := (div_le_iff₀ hT).1 hhigh
        change 0 ≤ r - ((n : ℝ) - 1) * T ∧ r - ((n : ℝ) - 1) * T ≤ T
        constructor <;> linarith
      have hleft_branch := (hu T ⟨by linarith [hT], le_rfl⟩).scomp_of_eq t hleft_inner hleft_maps hleft_arg.symm
      have hleft_branch' : HasDerivWithinAt
          (fun r => u (r - ((n : ℝ) - 1) * T)) (X.eval (u T))
          (Set.Icc (t - T / 2) t) t := by
        simpa only [Function.comp_def, one_smul] using hleft_branch
      have hleft_deriv : HasDerivWithinAt γ (X.eval (γ t))
          (Set.Icc (t - T / 2) t) t := by
        have hbase : X.eval (γ t) = X.eval (u T) := by rw [hγ_t, hclose]
        rw [hbase]
        refine hleft_branch'.congr_of_eventuallyEq_of_mem ?_ ⟨by linarith, le_rfl⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        by_cases hrt : r = t
        · subst hrt
          rw [hγ_t, hleft_arg, hclose]
        · have hrt' : r < t := lt_of_le_of_ne hr.2 hrt
          have hquot : r / T ∈ Set.Ico ((n : ℝ) - 1) (n : ℝ) := by
            constructor
            · apply (le_div_iff₀ hT).2
              linarith [hr.1, ht_eq, hT]
            · exact (div_lt_iff₀ hT).2 (by linarith [hrt', ht_eq])
          have hfloor : ⌊r / T⌋ = n - 1 := by
            apply Int.floor_eq_on_Ico (n - 1)
            simpa only [Int.cast_sub, Int.cast_one, sub_add_cancel] using hquot
          change u (Int.fract (r / T) * T) = u (r - ((n : ℝ) - 1) * T)
          rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
          congr 1
          field_simp
          norm_num [Int.cast_sub]
      have hright_inner : HasDerivWithinAt
          (fun r : ℝ => r - (n : ℝ) * T) 1 (Set.Icc t (t + T / 2)) t := by
        simpa only [id_eq] using (hasDerivWithinAt_id t (Set.Icc t (t + T / 2))).sub_const ((n : ℝ) * T)
      have hright_arg : t - (n : ℝ) * T = 0 := by
        rw [← hn_eq]
        field_simp
        ring
      have hright_maps : Set.MapsTo (fun r : ℝ => r - (n : ℝ) * T)
          (Set.Icc t (t + T / 2)) (Set.Icc 0 T) := by
        intro r hr
        have hlow : (n : ℝ) ≤ r / T := by
          apply (le_div_iff₀ hT).2
          linarith [hr.1, ht_eq]
        have hhigh : r / T ≤ (n : ℝ) + 1 := by
          apply (div_le_iff₀ hT).2
          linarith [hr.2, ht_eq, hT]
        have hlo := (le_div_iff₀ hT).1 hlow
        have hhi := (div_le_iff₀ hT).1 hhigh
        change 0 ≤ r - (n : ℝ) * T ∧ r - (n : ℝ) * T ≤ T
        constructor <;> linarith
      have hright_branch := (hu 0 ⟨le_rfl, by linarith [hT]⟩).scomp_of_eq t hright_inner hright_maps hright_arg.symm
      have hright_branch' : HasDerivWithinAt
          (fun r => u (r - (n : ℝ) * T)) (X.eval (u 0))
          (Set.Icc t (t + T / 2)) t := by
        simpa only [Function.comp_def, one_smul] using hright_branch
      have hright_deriv : HasDerivWithinAt γ (X.eval (γ t))
          (Set.Icc t (t + T / 2)) t := by
        have hbase : X.eval (γ t) = X.eval (u 0) := by rw [hγ_t]
        rw [hbase]
        refine hright_branch'.congr_of_eventuallyEq_of_mem ?_ ⟨le_rfl, by linarith⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hquot : r / T ∈ Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
          constructor
          · apply (le_div_iff₀ hT).2
            linarith [hr.1, ht_eq]
          · apply (div_lt_iff₀ hT).2
            have hrt : r < t + T := by linarith [hr.2, hT]
            linarith [hrt, ht_eq]
        have hfloor : ⌊r / T⌋ = n := by
          apply Int.floor_eq_on_Ico n
          exact hquot
        change u (Int.fract (r / T) * T) = u (r - (n : ℝ) * T)
        rw [show Int.fract (r / T) = r / T - (⌊r / T⌋ : ℝ) by rfl, hfloor]
        congr 1
        field_simp
      have hunion_mem : Set.Icc (t - T / 2) t ∪ Set.Icc t (t + T / 2) ∈ 𝓝 t := by
        rw [show Set.Icc (t - T / 2) t ∪ Set.Icc t (t + T / 2) =
            Set.Icc (t - T / 2) (t + T / 2) by
          ext r
          simp only [Set.mem_union, Set.mem_Icc]
          constructor
          · intro h
            rcases h with h | h <;> constructor <;> linarith
          · intro h
            by_cases hrt : r ≤ t
            · exact Or.inl ⟨h.1, hrt⟩
            · exact Or.inr ⟨le_of_not_ge hrt, h.2⟩]
        exact Icc_mem_nhds (by linarith [hT]) (by linarith [hT])
      exact (hleft_deriv.union hright_deriv).hasDerivAt hunion_mem
  have hγ_zero : γ 0 = u 0 := by
    dsimp [γ]
    simp [Int.fract]
  exact ⟨γ, hγ_deriv, hγ_periodic, hγ_range, hγ_zero⟩


theorem isPeriodicOrbit_of_closed_integral_curve
    {X : QuadField} {u : ℝ → ℝ × ℝ} {T : ℝ}
    (hT : 0 < T)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt u (X.eval (u t)) (Set.Icc 0 T) t)
    (hclose : u T = u 0)
    (hnonconst : ∃ t ∈ Set.Ico (0 : ℝ) T, u t ≠ u 0) :
    IsPeriodicOrbit X (u '' Set.Icc 0 T) := by
  obtain ⟨γ, hγ_ode, hγ_periodic, hγ_range, hγ_zero⟩ :=
    periodicize_closed_curve hT hu hclose
  refine ⟨γ, T, hT, hγ_ode, hγ_periodic, hγ_range.symm, ?_⟩
  obtain ⟨t, ht, hne⟩ := hnonconst
  have ht0 : 0 ≤ t := ht.1
  have hut : u t ∈ Set.range γ := by
    rw [hγ_range]
    exact ⟨t, ⟨ht0, ht.2.le⟩, rfl⟩
  obtain ⟨t', ht'⟩ := hut
  refine ⟨t', ?_⟩
  rw [ht', hγ_zero]
  exact hne


lemma concat_within_two
    {X : QuadField} {u v : ℝ → ℝ × ℝ} {d e : ℝ}
    (hd : 0 < d) (he : 0 < e)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) d,
      HasDerivWithinAt u (X.eval (u t)) (Set.Icc 0 d) t)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) e,
      HasDerivWithinAt v (X.eval (v t)) (Set.Icc 0 e) t)
    (hmatch : u d = v 0) :
    ∃ w : ℝ → ℝ × ℝ,
      (∀ t ∈ Set.Icc (0 : ℝ) (d + e),
        HasDerivWithinAt w (X.eval (w t)) (Set.Icc 0 (d + e)) t) ∧
      (∀ t ∈ Set.Icc 0 d, w t = u t) ∧
      (∀ t ∈ Set.Icc d (d + e), w t = v (t - d)) := by
  let w : ℝ → ℝ × ℝ := fun t => if t ≤ d then u t else v (t-d)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (d+e),
      HasDerivWithinAt w (X.eval (w t)) (Set.Icc 0 (d+e)) t := by
    intro t ht
    by_cases hlt : t < d
    · have hset : Set.Icc 0 d =ᶠ[𝓝 t] Set.Icc 0 (d+e) := by
        filter_upwards [Iio_mem_nhds hlt] with r hr
        constructor
        · intro h
          exact ⟨h.1, by linarith [h.2, he]⟩
        · intro h
          exact ⟨h.1, (Set.mem_Iio.1 hr).le⟩
      have hbase := hu t ⟨ht.1, hlt.le⟩
      have hbase' := hbase.congr_set hset
      have hfun : w =ᶠ[𝓝[Set.Icc 0 (d+e)] t] u := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r hr
        simp [w, (Set.mem_Iio.1 hr).le]
      have hwt : w t = u t := by simp [w, hlt.le]
      rw [hwt]
      exact hbase'.congr_of_eventuallyEq_of_mem hfun ht
    · by_cases heq : t = d
      · subst t
        have hleft : HasDerivWithinAt w (X.eval (w d)) (Set.Icc 0 d) d := by
          have h := hu d ⟨hd.le, le_rfl⟩
          rw [show w d = u d by simp [w]]
          refine h.congr_of_eventuallyEq_of_mem ?_ ⟨hd.le, le_rfl⟩
          filter_upwards [self_mem_nhdsWithin] with r hr
          simp [w, hr.2]
        have harg : HasDerivWithinAt (fun r : ℝ => r-d) 1
            (Set.Icc d (d+e)) d :=
          (hasDerivWithinAt_id d _).sub_const d
        have hmap : Set.MapsTo (fun r : ℝ => r-d)
            (Set.Icc d (d+e)) (Set.Icc 0 e) := by
          intro r hr
          constructor <;> linarith [hr.1, hr.2]
        have hright0 := hv 0 ⟨le_rfl, he.le⟩
        have hright := hright0.scomp_of_eq d harg hmap (by simp)
        have hright' : HasDerivWithinAt (fun r => v (r-d))
            (X.eval (v 0)) (Set.Icc d (d+e)) d := by
          simpa only [Function.comp_def, one_smul] using hright
        have hbase : X.eval (w d) = X.eval (v 0) := by
          simp [w, hmatch]
        rw [hbase] at hleft
        have hevent : w =ᶠ[𝓝[Set.Icc d (d+e)] d]
            (fun r => v (r-d)) := by
          filter_upwards [self_mem_nhdsWithin] with r hr
          by_cases hr_eq : r = d
          · subst r
            simp [w, hmatch]
          · have hrgt : d < r := lt_of_le_of_ne hr.1 (Ne.symm hr_eq)
            simp [w, not_le.2 hrgt]
        have hrightw := hright'.congr_of_eventuallyEq_of_mem hevent
          ⟨le_rfl, by linarith⟩
        have hseteq : Set.Icc 0 (d+e) = Set.Icc 0 d ∪ Set.Icc d (d+e) := by
          ext r
          simp only [Set.mem_Icc, Set.mem_union]
          constructor
          · intro hr
            by_cases h : r ≤ d
            · exact Or.inl ⟨hr.1,h⟩
            · exact Or.inr ⟨le_of_not_ge h,hr.2⟩
          · intro hr
            rcases hr with hr | hr
            · exact ⟨hr.1, by linarith [hr.2, he]⟩
            · exact ⟨by linarith [hd, hr.1], hr.2⟩
        rw [hseteq]
        rw [hbase]
        exact hleft.union hrightw
      · have hgt : d < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hset : Set.Icc d (d+e) =ᶠ[𝓝 t] Set.Icc 0 (d+e) := by
          filter_upwards [Ioi_mem_nhds hgt] with r hr
          constructor
          · intro h
            exact ⟨by linarith [h.1], h.2⟩
          · intro h
            exact ⟨by linarith [Set.mem_Ioi.1 hr], h.2⟩
        have hbase := hv (t-d) ⟨by linarith, by linarith [ht.2]⟩
        have harg : HasDerivWithinAt (fun r : ℝ => r-d) 1
            (Set.Icc d (d+e)) t :=
          (hasDerivWithinAt_id t _).sub_const d
        have hmap : Set.MapsTo (fun r : ℝ => r-d)
            (Set.Icc d (d+e)) (Set.Icc 0 e) := by
          intro r hr
          constructor <;> linarith [hr.1,hr.2]
        have hc := hbase.scomp_of_eq t harg hmap (by rfl)
        have hc' : HasDerivWithinAt (fun r => v (r-d))
            (X.eval (v (t-d))) (Set.Icc d (d+e)) t := by
          simpa only [Function.comp_def, one_smul] using hc
        have hc'' := hc'.congr_set hset
        have hwt : w t = v (t-d) := by simp [w, not_le.2 hgt]
        rw [hwt]
        have hfun : w =ᶠ[𝓝[Set.Icc 0 (d+e)] t]
            (fun r => v (r-d)) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with r hr
          have hr' : d < r := Set.mem_Ioi.1 hr
          change (if r ≤ d then u r else v (r-d)) = v (r-d)
          rw [ite_eq_right (not_le.2 hr')]
        exact hc''.congr_of_eventuallyEq_of_mem hfun ht
  refine ⟨w, hderiv, ?_, ?_⟩
  · intro t ht
    simp [w, ht.2]
  · intro t ht
    by_cases hle : t ≤ d
    · have : t = d := le_antisymm hle ht.1
      subst t
      simp [w, hmatch]
    · simp [w, hle]


end I41
