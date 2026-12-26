module

public import FourCycles.Projection
public import Mathlib.Analysis.ODE.PicardLindelof

@[expose] public section

/-!
# Forward solutions in a compact trapping region

Continuation uses local existence, a uniform positive step on a compact set,
and concatenation. No completeness of the quadratic field is needed.
-/

namespace FourCycles
open Set Filter
open scoped Topology

namespace Field
variable (F : Field)

def ArcODE (z : ℝ → Plane) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivAt z (F.eval (z t)) t

def Traps (K : Set Plane) : Prop :=
  ∀ {z : ℝ → Plane} {a b : ℝ}, F.ArcODE z a b → z a ∈ K → ∀ t ∈ Icc a b, z t ∈ K

theorem uniform_step {K : Set Plane} (hK : IsCompact K) :
    ∃ d > (0:ℝ), ∀ x ∈ K, ∃ z : ℝ → Plane, z 0 = x ∧ F.ArcODE z 0 d := by
  let U (d : {d : ℝ // 0 < d}) :=
    {x : Plane | ∃ z : ℝ → Plane, z 0 = x ∧ F.ArcODE z 0 d}
  have hanti (a b : {d : ℝ // 0 < d}) (h : a.val ≤ b.val) :
      interior (U b) ⊆ interior (U a) := by
    apply interior_mono
    rintro x ⟨z,hz,hd⟩
    exact ⟨z,hz,fun t ht => hd t ⟨ht.1,ht.2.trans h⟩⟩
  have hdir : Directed (· ⊆ ·) (fun d => interior (U d)) := by
    intro a b
    rcases le_total a.val b.val with h|h
    · exact ⟨a,Subset.rfl,hanti a b h⟩
    · exact ⟨b,hanti b a h,Subset.rfl⟩
  have hsub : K ⊆ ⋃ d, interior (U d) := by
    intro x _
    obtain ⟨r,hr,ε,hε,h⟩ :=
      (F.smooth.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine mem_iUnion.mpr ⟨⟨ε/2,by positivity⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
    obtain ⟨z,hz,hd⟩ := h y hy
    refine ⟨z,hz,?_⟩
    intro t ht
    change 0 ≤ t ∧ t ≤ ε/2 at ht
    exact hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  letI : Nonempty {d : ℝ // 0 < d} := ⟨⟨1,by norm_num⟩⟩
  obtain ⟨d,hd⟩ := hK.elim_directed_cover _ (fun _ => isOpen_interior) hsub hdir
  exact ⟨d.val,d.property,fun x hx => show x ∈ U d from interior_subset (hd hx)⟩

theorem join_arc {a b c : ℝ} {z w : ℝ → Plane} (hab : a ≤ b) (hbc : b ≤ c)
    (hz : F.ArcODE z a b) (hw : F.ArcODE w b c) (he : z b = w b) :
    ∃ v, v a = z a ∧ F.ArcODE v a c := by
  let v (t : ℝ) := if t ≤ b then z t else w t
  have hl : EqOn v z (Iic b) := by intro t ht; exact ite_eq_left ht
  have hr : EqOn v w (Ici b) := by
    intro t ht
    change b ≤ t at ht
    rcases lt_or_eq_of_le ht with h|rfl
    · exact ite_eq_right h.not_ge
    · exact (hl (show b ≤ b from le_rfl)).trans he
  refine ⟨v,hl hab,?_⟩
  intro t ht
  have H (hh : t ≤ b) : HasDerivWithinAt v (F.eval (v t)) (Iic b) t := by
    rw [hl hh]
    exact (hz t ⟨ht.1,hh⟩).hasDerivWithinAt.congr hl (hl hh)
  have J (hh : b ≤ t) : HasDerivWithinAt v (F.eval (v t)) (Ici b) t := by
    rw [hr hh]
    exact (hw t ⟨hh,ht.2⟩).hasDerivWithinAt.congr hr (hr hh)
  rcases lt_trichotomy t b with h|rfl|h
  · exact (H h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((H le_rfl).union (J le_rfl)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (J h.le).hasDerivAt (Ici_mem_nhds h)

theorem long_arc {K : Set Plane} (hc : IsCompact K) (hk : F.Traps K)
    {x : Plane} (hx : x ∈ K) (T : ℝ) :
    ∃ z : ℝ → Plane, z 0 = x ∧ F.ArcODE z 0 T := by
  obtain ⟨d,hd,has⟩ := F.uniform_step hc
  have h (n : ℕ) : ∃ z : ℝ → Plane, z 0 = x ∧ F.ArcODE z 0 ((n:ℝ)*d) := by
    induction n with
    | zero =>
      obtain ⟨z,hz,hz'⟩ := has x hx
      exact ⟨z,hz,fun t ht => hz' t ⟨ht.1, ht.2.trans (by simp [hd.le])⟩⟩
    | succ n ih =>
      obtain ⟨z,hz,hz'⟩ := ih
      let b := (n:ℝ)*d
      have hb : 0 ≤ b := mul_nonneg (by positivity) hd.le
      have he : ((n+1:ℕ):ℝ)*d = b+d := by simp [b,add_mul]
      rw [he]
      obtain ⟨w,hw,hw'⟩ := has (z b) (hk hz' (hz.symm ▸ hx) b ⟨hb,le_rfl⟩)
      have hshift : F.ArcODE (fun t => w (t-b)) b (b+d) := by
        intro t ht
        have h := hw' (t-b) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simpa only [Function.comp_def,one_smul] using
          h.scomp (h := fun x : ℝ => x-b) t ((hasDerivAt_id' t).sub_const b)
      obtain ⟨v,hv,hv'⟩ := F.join_arc hb (le_add_of_nonneg_right hd.le) hz' hshift (by simp [hw])
      exact ⟨v,hv.trans hz,hv'⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  obtain ⟨z,hz,hz'⟩ := h n
  exact ⟨z,hz,fun t ht => hz' t ⟨ht.1,ht.2.trans ((div_lt_iff₀ hd).mp hn).le⟩⟩

end Field
end FourCycles
