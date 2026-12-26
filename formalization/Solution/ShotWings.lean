module

public import Solution.ShotData

/-! ### Matching signed reciprocal abscissas on the left and right sections -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three.Law

variable {L : Law} {J : Cuts} {q : Param} {ε β z s N : ℝ}

theorem near_left (ε u : ℝ) (hn : 0 < N) (hu : u ≠ 0) :
    sidePoint ε N u = lowPoint ε (-(1/N)) ((-1/N)*u) := by
  ext <;> dsimp [sidePoint,lowPoint,point] <;> field_simp

theorem near_right (ε u : ℝ) (hn : 0 < N) (hu : u ≠ 0) :
    sidePoint ε (-N) u = lowPoint ε (1/N) ((1/N)*u) := by
  ext <;> dsimp [sidePoint,lowPoint,point] <;> field_simp

theorem GoodLeg.on_left (h : L.GoodLeg J q (-1) s) (hm : Models q ε β) (hn : 0 < J.N) :
    Moves (L.X ε β q.1) (sidePoint ε s (signed (-1) J.Z))
      (lowPoint ε (-(1/J.N)) (L.leg J q (-1) s)) := by
  obtain ⟨hu,u,hp⟩ := h
  have hs : s < J.N := by linarith
  rw [neg_neg,one_mul] at hp
  have hx := (System.path_iff hs.le).mp hp
  have ht := reg_move hm hs hx.2
  have hu := left_ne_zero_of_mul (show 0 < u J.N * L.cross q 1 J.N (u J.N) from
    (hx.2 _ (right_mem_Icc.mpr hs.le)).1).ne'
  rw [hx.1,near_left _ _ hn hu] at ht
  rwa [leg,neg_neg,one_mul,hp.exit]

theorem GoodLeg.on_right (h : L.GoodLeg J q 1 s) (hm : Models q ε β) (hn : 0 < J.N) :
    Moves (L.X ε β q.1) (lowPoint ε (1/J.N) (L.leg J q 1 s))
      (sidePoint ε s (signed 1 J.Z)) := by
  obtain ⟨hu,u,hp⟩ := h
  have hs : -J.N < s := by linarith
  rw [neg_one_mul] at hp
  have hd (t) (ht : t ∈ Icc (-J.N) s) :=
    hp.at_time (t := t) (by rw [uIcc_of_ge hs.le]; exact ht)
  have ht := reg_move hm hs hd
  have hu := left_ne_zero_of_mul (show 0 < u (-J.N) * L.cross q 1 (-J.N) (u (-J.N)) from
    (hd _ (left_mem_Icc.mpr hs.le)).1).ne'
  rw [show u s = signed 1 J.Z from hp.1,near_right _ _ hn hu] at ht
  rwa [leg,neg_one_mul,hp.exit]

theorem GoodSide.on_left (h : L.GoodSide J q (-1) z) (hm : Models q ε β) (hn : 0 < J.N) :
    Moves (L.X ε β q.1) (L.topPoint ε 1 z) (lowPoint ε (-(1/J.N)) (L.foot J q (-1) z)) := by
  rw [top_finish]
  apply Moves.trans _ (h.leg.on_left hm hn)
  obtain ⟨u,hu⟩ := h.exists_path
  have ht := ramp_move (L := L) (j := -1) (u := u) (z₁ := J.Z) (z₀ := z) hm
    (by simpa using h.clock) (fun _ hi => hu.at_time hi)
  rwa [land,hu.exit,← show u z = L.ray (-1) from hu.1]

theorem GoodSide.on_right (h : L.GoodSide J q 1 z) (hm : Models q ε β) (hn : 0 < J.N) :
    Moves (L.X ε β q.1) (lowPoint ε (1/J.N) (L.foot J q 1 z)) (L.topPoint ε (-1) z) := by
  rw [top_start]
  apply Moves.trans (h.leg.on_right hm hn)
  obtain ⟨u,hu⟩ := h.exists_path
  have ht := ramp_move (L := L) (j := 1) (u := u) (z₀ := J.Z) (z₁ := z) hm
    (by linarith only [h.clock]) (fun _ hi => hu.at_time (by rwa [uIcc_comm]))
  rwa [land,hu.exit,← show u z = L.ray 1 from hu.1]

end DH5.Three.Law
end
