module

public import Solution.Classification
public import Solution.Localization

/-! ### Uniform upper bounds for multiplicity and cardinality -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {X : QuadField} {C D : Orbit} {m : Point}

def enclosed (X : QuadField) (m : Point) :=
  cycleMultiplicityIn X (fun C => inside C m)

theorem isolated_mono {P Q : Orbit → Prop}
    (h : ∀ C, IsLimitCycle X C → P C → Q C) :
    cycleMultiplicityIn X P ≤ cycleMultiplicityIn X Q :=
  iSup₂_le fun s hs => le_iSup₂_of_le s (fun C hc => ⟨(hs C hc).1,
    h _ (hs C hc).1 (hs C hc).2⟩) le_rfl

theorem enclosed_le {S : Finset Orbit} (hc : ∀ C, marked X m C → C ∈ S) :
    enclosed X m ≤ ∑ C ∈ S, limitCycleMultiplicity X C := by
  refine iSup₂_le fun s h => Finset.sum_le_sum_of_subset ?_
  exact fun C hC => hc C ⟨(h C hC).1.1,(h C hC).2⟩

theorem enclosed_single (hs : sole (marked X m) C) :
    enclosed X m ≤ limitCycleMultiplicity X C := by
  classical
  simpa using enclosed_le (X := X) (m := m) (S := {C})
    (fun D hd => Finset.mem_singleton.mpr ((hs D).mp hd))

theorem firstAlternative.enclosed_le (hc : firstAlternative X m) : enclosed X m ≤ 1 := by
  rcases hc with h|⟨C,hc,hs,_⟩
  · simpa using (DH5.enclosed_le (X := X) (m := m) (S := ∅)
      (fun C hC => (h C hC).elim)).trans (by simp : (∑ C ∈ (∅ : Finset Orbit),
        limitCycleMultiplicity X C) ≤ 1)
  exact (enclosed_single hc).trans_eq hs.2.1

theorem configuration.enclosed_le (hc : configuration X m) : enclosed X m ≤ 2 := by
  classical
  rcases hc with h|⟨C,hc,hs,_⟩|⟨C,D,h⟩
  · exact h.enclosed_le.trans (by norm_num)
  · exact (enclosed_single hc).trans_eq hs.2
  apply (DH5.enclosed_le (X := X) (m := m) (S := {C,D}) (fun E he => by
    simpa using (h.2.1 E).mp he)).trans
  rw [Finset.sum_insert (by simp [h.1]),Finset.sum_singleton,h.2.2.2.1.2.1,h.2.2.2.2.2.1.2.1]
  norm_num

theorem configuration.count_le (hc : configuration X m) {ρ : ℝ}
    (h : ∀ C, IsPeriodicOrbit X C → (gap C < ρ ↔ inside C m)) : count X ρ ≤ 2 := by
  let S := {C : Orbit | marked X m C}
  apply (encard_le_encard (s := {C : Orbit | IsLimitCycle X C ∧ gap C < ρ}) (t := S) (fun C hh => ⟨hh.1.1,(h C hh.1.1).mp hh.2⟩)).trans
  rcases hc with (h'|⟨C,hc,_⟩)|⟨C,hc,_⟩|⟨C,D,h⟩
  · have he : S = ∅ := eq_empty_iff_forall_notMem.mpr h'
    simp [he]
  · exact (encard_le_encard (s := S) (t := {C}) (fun E hh => (hc E).mp hh)).trans (by simp)
  · exact (encard_le_encard (s := S) (t := {C}) (fun E hh => (hc E).mp hh)).trans (by simp)
  exact (encard_le_encard (s := S) (t := {C,D})
    (fun E hh => (h.2.1 E).mp hh)).trans_eq (encard_pair h.1)

theorem mass_enclosed {ρ : ℝ} (h : ∀ C, IsPeriodicOrbit X C → (gap C < ρ ↔ inside C m)) :
    mass X ρ ≤ enclosed X m := isolated_mono fun C hh => (h C hh.1).mp

theorem uniform_upper : 2 ∈ bounds mass ∧ 2 ∈ bounds count := by
  obtain ⟨ρ,hρ,hh⟩ := uniform_iff
  obtain ⟨η,hη,h⟩ := Metric.eventually_nhds_iff.mp ((hh ρ ⟨hρ,le_rfl⟩).and classification)
  have ha (X : QuadField) (hx : ‖X-base‖ < η) : mass X ρ ≤ 2 ∧ count X ρ ≤ 2 := by
    obtain ⟨⟨m,hm,hu⟩,hc⟩ := h (show dist X base < η by rwa [dist_eq_norm])
    exact ⟨(mass_enclosed hu).trans (hc m hm.1).enclosed_le,(hc m hm.1).count_le hu⟩
  exact ⟨⟨η,hη,ρ,hρ,fun X hx => (ha X hx).1⟩,η,hη,ρ,hρ,fun X hx => (ha X hx).2⟩

end DH5
end
