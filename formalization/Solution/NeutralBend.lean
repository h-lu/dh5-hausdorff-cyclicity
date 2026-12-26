module

public import Solution.PathAttraction

/-! ### The outward bend on every radial section in the original coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

open Pathway Window

def Bent (X : QuadField) (m : Point) (C : Orbit) := ∀ z ∈ C, ∃ T R τ r,
  IsFirstReturnMap X C z (z-m) T R τ r ∧ 0 < iteratedDeriv 2 (disp R) 0

theorem Reduction.bent {X : QuadField} {m : Point} {C : Orbit} {p : Params} {B : Basis2}
    (h : Reduction X m C p B) (hb : positiveBend (normalField p) (pull m B C)) :
    Bent X m C := by
  intro z hz
  let A := affine m B
  obtain ⟨T,R,τ,r,hr,hp⟩ := hb (A.symm z) (mem_image_of_mem _ hz)
  have hh := QuadField.isFirstReturnMap_pushforward (A := A) h.pos hr
  have he : A '' pull m B C = C := by rw [pull,image_image]; simp [A]
  have hl : A.linear (A.symm z) = z-m := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact A.apply_symm_apply z
  rw [← h.push,he,A.apply_symm_apply,hl] at hh
  exact ⟨_,_,_,_,hh,hp⟩

theorem neutral_bend :
    ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → ∀ C, marked X m C →
      floquetMultiplier X C = 1 → Bent X m C := by
  by_contra hn
  obtain ⟨X,hx,h⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually local_limits)
  have ha (i : ℕ) : ∃ m C p B, Trial (X i) m C p B ∧ localZero (X i) m ∧
      floquetMultiplier (X i) C = 1 ∧ ¬ Bent (X i) m C := by
    obtain ⟨hb,hh⟩ := h i
    push Not at hb
    obtain ⟨m,hm,C,hc,ht,hn⟩ := hb
    obtain ⟨hs,hr⟩ := hh m hm
    obtain ⟨p,B,he⟩ := Reduction.exists_of hc hs.1.1 hs.2.2.1 hr
    exact ⟨m,C,p,B,⟨he,ht.ge⟩,hm,ht,hn⟩
  choose m C p B ht hl hu hw using ha
  obtain ⟨φ,q,hφ,hq⟩ := take_limit ht
  have hm := (mark_limit hx (Eventually.of_forall hl)).1
  obtain ⟨ho,hh⟩ := normalized_seq (hx.comp hφ) (hm.comp hφ) (C := C ∘ φ) (p := p ∘ φ)
    (B := B ∘ φ) (fun i => ht (φ i)) hq
  obtain ⟨i,hi⟩ := (line_tests _ _ _ ho.norm ho.coeff fun i => ⟨ho.orbit i,hh i⟩).2.exists
  exact hw _ ((ht (φ i)).bent (hi ((ht (φ i)).mult.symm.trans (hu _))))

end DH5
end
