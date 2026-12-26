module

public import Solution.Disk

/-! ### Transport of the enclosed mark and the orbit -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5

def affine (m : Point) (B : Point ≃ₗ[ℝ] Point) : Point ≃ᵃ[ℝ] Point :=
  B.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Point m)

@[simp] theorem affine_apply (m : Point) (B : Point ≃ₗ[ℝ] Point) (z : Point) :
    affine m B z = m + B z := rfl

@[simp] theorem affine_linear (m : Point) (B : Point ≃ₗ[ℝ] Point) :
    (affine m B).linear = B := by ext <;> rfl

theorem inside_image_homeomorph (A : Point ≃ₜ Point) (C : Orbit) (m : Point) :
    inside (A '' C) (A m) ↔ inside C m := by
  have he (s : Orbit) : Bornology.IsBounded (A '' s) ↔ Bornology.IsBounded s := by
    refine ⟨fun hs => ?_,fun hs =>
      (hs.isCompact_closure.image A.continuous).isBounded.subset (image_mono subset_closure)⟩
    apply (hs.isCompact_closure.image A.symm.continuous).isBounded.subset
    intro z hz
    exact ⟨A z,subset_closure (mem_image_of_mem A hz),A.symm_apply_apply z⟩
  by_cases h : m ∈ C
  · exact iff_of_false (fun h' => h'.1 (mem_image_of_mem _ h)) (fun h' => h'.1 h)
  have hh : A m ∉ A '' C := fun h' => h ((A.injective.mem_set_image).mp h')
  unfold inside
  rw [and_iff_right hh, and_iff_right h, ← A.image_compl, ← A.image_connectedComponentIn h, he]

theorem inside_affine (A : Point ≃ᵃ[ℝ] Point) (C : Orbit) (m : Point) :
    inside (A '' C) (A m) ↔ inside C m :=
  inside_image_homeomorph A.toContinuousAffineEquiv.toHomeomorph C m

theorem marked_push {X : QuadField} {m : Point} {C : Orbit}
    (A : Point ≃ᵃ[ℝ] Point) {l : ℝ} (hl : 0 < l) :
    marked (X.pushforward A l) (A m) (A '' C) ↔ marked X m C := by
  rw [marked, marked, QuadField.isPeriodicOrbit_pushforward hl, inside_affine]

theorem eq_push {X Y : QuadField} {A : Point ≃ᵃ[ℝ] Point} {l : ℝ}
    (h : ∀ v, X.eval (A v) = l • A.linear (Y.eval v)) : X = Y.pushforward A l := by
  apply QuadField.ext_of_eval_eq
  intro p
  rw [QuadField.pushforward_eval, ← h, A.apply_symm_apply]

theorem marked_pull {X Y : QuadField} {m : Point} {C : Orbit}
    {B : Point ≃ₗ[ℝ] Point} {l : ℝ} (hl : 0 < l)
    (h : ∀ v, X.eval (m + B v) = l • B (Y.eval v)) (hC : marked X m C) :
    marked Y 0 ((affine m B).symm '' C) := by
  have he : X = Y.pushforward (affine m B) l :=
    eq_push (by simpa only [affine_apply, affine_linear] using h)
  rw [← marked_push (affine m B) hl, ← he]
  have hi : (affine m B) '' ((affine m B).symm '' C) = C := by
    rw [image_image]
    simp
  rw [hi, affine_apply, map_zero, add_zero]
  exact hC

/-- A two-column coordinate change. -/
def columns (u v : Point) : Point →ₗ[ℝ] Point where
  toFun p := p.1 • u + p.2 • v
  map_add' p q := by dsimp; rw [add_smul,add_smul]; abel
  map_smul' c p := by simp [smul_add,smul_smul]

def basisMap (u v : Point) (h : det2 u v ≠ 0) : Point ≃ₗ[ℝ] Point :=
  LinearEquiv.ofInjectiveEndo (columns u v) (by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    dsimp [columns] at h₁ h₂
    apply Prod.ext
    · exact (mul_eq_zero.mp (show p.1 * det2 u v = 0 by
        unfold det2; linear_combination v.2 * h₁ - v.1 * h₂)).resolve_right h
    · exact (mul_eq_zero.mp (show p.2 * det2 u v = 0 by
        unfold det2; linear_combination u.1 * h₂ - u.2 * h₁)).resolve_right h)

theorem basisMap_apply (u v : Point) (h : det2 u v ≠ 0) (p : Point) :
    basisMap u v h p = p.1 • u + p.2 • v := rfl

def diagonal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Point ≃ₗ[ℝ] Point :=
  basisMap (a,0) (0,b) (by simpa [det2] using mul_ne_zero ha hb)

@[simp] theorem diagonal_apply (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (p : Point) :
    diagonal a b ha hb p = (a*p.1,b*p.2) := by
  ext <;> simp [diagonal, basisMap_apply,mul_comm]

def sizeSq (p : Point) : ℝ := p.1^2 + p.2^2

theorem sizeSq_pos {p : Point} (h : p ≠ 0) : 0 < sizeSq p := by
  unfold sizeSq
  by_cases e : p.1 = 0
  · have he : p.2 ≠ 0 := fun h' => h (Prod.ext e h')
    positivity
  positivity

theorem sizeSq_smul (r : ℝ) (p : Point) : sizeSq (r • p) = r^2 * sizeSq p := by
  dsimp [sizeSq]; ring

theorem sizeSq_cont : Continuous sizeSq := by unfold sizeSq; fun_prop

/-- The closest point is a radial extremum, and the closed ball up to it lies in the disk. -/
theorem nearest {X : QuadField} {C : Orbit} (h : marked X 0 C) :
    ∃ z ∈ C, 0 < sizeSq z ∧ z.1 * (X.eval z).1 + z.2 * (X.eval z).2 = 0 ∧
      ∀ w, sizeSq w ≤ sizeSq z → w ∈ disk C := by
  obtain ⟨γ,rfl⟩ := exists_loop h.1
  have h₀ : (0 : Point) ∉ range γ.z := h.2.1
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := γ.compact.exists_isMinOn (range_nonempty _) sizeSq_cont.continuousOn
  have hz := sizeSq_pos (show γ.z t ≠ 0 from fun he => h₀ ⟨t,he⟩)
  refine ⟨γ.z t, mem_range_self t, hz, ?_, ?_⟩
  · have hm : IsLocalMin (fun r => (γ.z r).1 ^ 2 + (γ.z r).2 ^ 2) t :=
      Eventually.of_forall fun r => ht (mem_range_self r)
    have hd := γ.ode t
    rw [eval_asField] at hd
    have dx : HasDerivAt (fun s => (γ.z s).1) (X.eval (γ.z t)).1 t := hd.fst
    have dy : HasDerivAt (fun s => (γ.z s).2) (X.eval (γ.z t)).2 t := hd.snd
    have hf := hm.hasDerivAt_eq_zero ((dx.pow 2).add (dy.pow 2))
    push_cast at hf
    linarith only [hf]
  intro w hw
  by_cases he : w ∈ range γ.z
  · exact Or.inl he
  let S := (fun r : ℝ => r • w) '' Icc 0 1
  have hc : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
  have hsub : S ⊆ (range γ.z)ᶜ := by
    rintro _ ⟨r,hr,rfl⟩ hr'
    rcases hr.2.eq_or_lt with e|e
    · simp only [e,one_smul] at hr'; exact he hr'
    have hh : sizeSq (γ.z t) ≤ sizeSq (r • w) := ht hr'
    rw [sizeSq_smul] at hh
    exact hh.not_gt ((mul_le_mul_of_nonneg_left hw (sq_nonneg r)).trans_lt
      (mul_lt_of_lt_one_left hz (by nlinarith [hr.1])))
  have hm : (0 : Point) ∈ S := ⟨0,⟨le_rfl,zero_le_one⟩,zero_smul _ _⟩
  have hh : w ∈ S := ⟨1,⟨zero_le_one,le_rfl⟩,one_smul _ _⟩
  have hw' := hc.subset_connectedComponentIn hh hsub hm
  exact Or.inr ⟨he,by rw [connectedComponentIn_eq hw']; exact h.2.2⟩
end DH5
end
