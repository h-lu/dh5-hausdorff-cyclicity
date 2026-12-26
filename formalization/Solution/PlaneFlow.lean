module

public import Solution.Moving

/-! ### Planar passages from an initial graph to a vertical section -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Plane

open Scalar

structure Law where
  f : Eqn
  g : Eqn
  fx : Eqn
  fy : Eqn
  gx : Eqn
  gy : Eqn
  hx : Eqn
  hy : Eqn

def Law.trace (L : Law) (x y : ℝ) := L.fx x y + L.gy x y

def Rule (f fx fy : Eqn) := ∀ {x y : ℝ → ℝ} {a b t : ℝ}, HasDerivAt x a t →
  HasDerivAt y b t → HasDerivAt (fun s => f (x s) (y s)) (fx (x t) (y t)*a+fy (x t) (y t)*b) t

structure Smooth (L : Law) : Prop where
  fst : ContDiff ℝ (⊤ : ℕ∞) (uncurry L.f)
  snd : ContDiff ℝ (⊤ : ℕ∞) (uncurry L.g)
  df : Rule L.f L.fx L.fy
  dg : Rule L.g L.gx L.gy
  dh : Rule L.trace L.hx L.hy

def Solves (L : Law) (x y : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt x (L.f (x t) (y t)) t ∧ HasDerivAt y (L.g (x t) (y t)) t

structure Flow (L : Law) (j : ℝ → ℝ) (x T : ℝ) (X Y : Eqn) : Prop where
  start : ∀ᶠ z in 𝓝 x, X 0 z = z ∧ Y 0 z = j z
  smooth : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 3 (uncurry X) (t,x) ∧
    ContDiffAt ℝ 3 (uncurry Y) (t,x)
  ode : ∀ t ∈ Icc 0 T, ∀ᶠ u : Point in 𝓝 (t,x),
    Solves L (fun s => X s u.2) (fun s => Y s u.2) u.1

variable {L : Law} {j r w : ℝ → ℝ} {T a b : ℝ}

theorem family (hf : Smooth L) (hj : ContDiffAt ℝ 3 j (r 0)) (he : w 0 = j (r 0))
    (ha : a < 0) (hb : T < b) (ht : 0 < T) (h : ∀ t ∈ Icc a b, Solves L r w t) :
    ∃ X Y, Flow L j (r 0) T X Y ∧ ∀ t ∈ Icc 0 T, X t (r 0) = r t ∧ Y t (r 0) = w t := by
  let u := fun t => (r t,w t)
  let f := fun z : ℝ × Point => (L.f z.2.1 z.2.2,L.g z.2.1 z.2.2)
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) f univ :=
    ((hf.fst.comp contDiff_snd).prodMk (hf.snd.comp contDiff_snd)).contDiffOn
  have h₀ : ∀ t ∈ Icc a b, ((0:ℝ),u t) ∈ (univ : Set (ℝ × Point)) :=
    fun _ _ => mem_univ _
  have h₁ (t) (hi : t ∈ Icc a b) : HasDerivWithinAt u (f (0,u t)) (Icc a b) t :=
    ((h t hi).1.prodMk (h t hi).2).hasDerivWithinAt
  obtain ⟨S⟩ := exists_parametricODESolution ha.le (ht.trans hb).le isOpen_univ hf' h₀ rfl h₁
  let cl := clampIcc a b (ha.trans (ht.trans hb)).le
  let q := fun z => ((0:ℝ),z,j z)
  let φ := fun t z => S.solMap (q z) (cl t)
  have hq : q (r 0) = (0,u 0) := by simp [q,u,he]
  have hqc : ContDiffAt ℝ 3 q (r 0) := contDiffAt_const.prodMk (contDiffAt_id.prodMk hj)
  have htq : Tendsto q (𝓝 (r 0)) (𝓝 (0,u 0)) := hq ▸ hqc.continuousAt.tendsto
  have isIn (t) (hi : t ∈ Icc 0 T) : t ∈ Ioo a b := ⟨ha.trans_le hi.1,hi.2.trans_lt hb⟩
  refine ⟨fun t z => (φ t z).1,fun t z => (φ t z).2,⟨?_,?_,?_⟩,?_⟩
  · filter_upwards [htq.eventually S.solMap_zero] with z hz
    have hφ : φ 0 z = (z,j z) := by
      unfold φ
      rw [show cl 0 = ⟨0,ha.le,(ht.trans hb).le⟩ from
        Subtype.ext (clampIcc_of_mem _ ⟨ha.le,(ht.trans hb).le⟩)]
      exact hz ha.le (ht.trans hb).le
    rw [hφ]; exact ⟨rfl,rfl⟩
  · intro t hi
    have hs := parametricODESolution_joint_contDiffAt ha (ht.trans hb) isOpen_univ hf'
      h₀ rfl h₁ S (isIn t hi)
    rw [← hq] at hs
    have hv := (hs.of_le (WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))).comp (t,r 0)
        (show ContDiffAt ℝ 3 (fun p : Point => (p.1,q p.2)) (t,r 0) from
          contDiffAt_fst.prodMk (hqc.comp (f := Prod.snd) (t,r 0) contDiffAt_snd))
    exact ⟨hv.fst,hv.snd⟩
  · intro t hi
    have h₂ : Tendsto (fun z : Point => q z.2) (𝓝 (t,r 0)) (𝓝 (0,u 0)) :=
      htq.comp continuousAt_snd
    filter_upwards [h₂.eventually S.solMap_derivWithin,
      continuousAt_fst.eventually (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds (isIn t hi)))]
      with z hz hm
    have h₃ := hz (ha.trans (ht.trans hb)).le (cl z.1)
    change HasDerivWithinAt (fun t => φ t z.2) (f (0,φ z.1 z.2)) _ (cl z.1 : ℝ) at h₃
    rw [show (cl z.1 : ℝ) = z.1 from clampIcc_of_mem _ (Ioo_subset_Icc_self hm)] at h₃
    have h₄ := h₃.hasDerivAt (Icc_mem_nhds hm.1 hm.2)
    exact ⟨h₄.fst,h₄.snd⟩
  intro t hi
  have heq : φ t (r 0) = u t := by
    unfold φ; rw [hq,S.solMap_self,show (cl t : ℝ) = t from
      clampIcc_of_mem _ (Ioo_subset_Icc_self (isIn t hi))]
  dsimp only
  rw [heq]; exact ⟨rfl,rfl⟩

end DH5.Plane
end
