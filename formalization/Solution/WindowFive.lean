module

public import Solution.WindowNorm

/-! ### Five angles cannot pass the two line tests at the indicated separation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

def First (X : Phys) (d t : ℝ*) :=
  ∃ s, OnlyRoot X s ∧ Lim s 0 ∧ Tiny d (t-X.tan s)
def Second (X : Phys) (d t : ℝ*) :=
  X.C.size ≠ 0 ∧ ∃ z, Lim z 0 ∧ Tiny d (t-X.tan z) ∧
    Tiny (Cub.measured d X.C.size) (X.C.ev z)

variable {X : Phys} {d x y : ℝ*}

theorem First.narrow (h : First X d x) (k : First X d y) : Tiny d (x-y) := by
  obtain ⟨s,hs,_,hx⟩ := h
  obtain ⟨t,ht,_,hy⟩ := k
  rw [hs.2 t ht.1] at hy
  simpa only [sub_sub_sub_cancel_right] using hx.sub hy

theorem four (h : X.Close) (hd : d ≠ 0) (hb : Bdd d) {t : Fin 4 → ℝ*}
    (ht : ∀ i, Second X d (t i)) (hs : ∀ i j, i ≠ j → ¬ Tiny d (t i-t j)) : False := by
  have hn := (ht 0).1
  choose z hz he hp using fun i => (ht i).2
  have hm (i j : Fin 4) (hij : i ≠ j) : ¬ Tiny d (z i-z j) := by
    intro h'
    apply hs i j hij
    have hu := ((he i).add (h.compare (hz i) (hz j) h')).sub (he j)
    simpa only [sub_add_sub_cancel,sub_sub_sub_cancel_right] using hu
  have hx := Cub.interpolate hd hb (hz 0).bdd (hz 1).bdd (hz 2).bdd
    (hp 0) (hp 1) (hp 2) (hp 3) (hm 0 1 (by decide)) (hm 0 2 (by decide))
    (hm 0 3 (by decide)) (hm 1 2 (by decide)) (hm 1 3 (by decide)) (hm 2 3 (by decide))
  exact Tiny.self hn (Cub.tiny_size hx)

theorem five (h : X.Close) (hd : d ≠ 0) (hb : Bdd d) {t : Fin 5 → ℝ*}
    (ht : ∀ i, First X d (t i) ∨ Second X d (t i))
    (hs : ∀ i j, i ≠ j → ¬ Tiny d (t i-t j)) : False := by
  have hex : ∃ i, ∀ j, j ≠ i → Second X d (t j) := by
    by_cases ha : ∃ i, First X d (t i)
    · obtain ⟨i,hi⟩ := ha
      exact ⟨i,fun j hj => (ht j).resolve_left fun hh => hs j i hj (hh.narrow hi)⟩
    exact ⟨0,fun j _ => (ht j).resolve_left fun hj => ha ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩ := hex
  exact four (t := fun j => t (i.succAbove j)) h hd hb
    (fun j => hi _ (i.succAbove_ne j))
    (fun _ _ hj => hs _ _ (Fin.succAbove_right_injective.ne hj))

end DH5.Window
end
