module
/- Adapted from Haibo Lu, I41.Lower.Tracking. See REUSE.md. -/

public import DRR.Ports.Sections

@[expose] public section

/-!
Clipping a scalar ODE on a compact interval. We select solutions
which remain in the regular set of the given right-hand side.
The perturbed equations need no common Lipschitz bound.
-/
noncomputable section
open I41 Set Filter Topology Metric Function
open scoped NNReal

namespace DRR.Scalar

abbrev T := Icc (0:ℝ) 1
lemma zero_T : (0:ℝ) ∈ T := ⟨le_rfl, zero_le_one⟩
lemma one_T : (1:ℝ) ∈ T := ⟨zero_le_one,le_rfl⟩

/-- Compactness with a free parameter filter, relative in the compact variable. -/
lemma compact_uniform {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {K : Set β} (hK : IsCompact K) {Q : α → β → Prop}
    (h : ∀ x ∈ K, ∀ᶠ w in l ×ˢ 𝓝[K] x, Q w.1 w.2) :
    ∀ᶠ i in l, ∀ x ∈ K, Q i x := by
  have hs : ∀ x ∈ K, ∀ᶠ w in l ×ˢ 𝓝 x, w.2 ∈ K → Q w.1 w.2 := by
    intro x hx
    obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp (h x hx)
    refine eventually_prod_iff.mpr ⟨a,ha,fun y => y ∈ K → b y,?_,fun {_} hi {_} hj hk => hab hi (hj hk)⟩
    exact eventually_nhdsWithin_iff.mp hb
  have hs' : ∀ᶠ w in l ×ˢ 𝓝ˢ K, w.2 ∈ K → Q w.1 w.2 := hK.mem_prod_nhdsSet_of_forall hs
  obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp hs'
  exact ha.mono fun _ hi x hx => hab hi (show b x from mem_of_mem_nhds (nhds_le_nhdsSet hx hb)) hx

abbrev RHS := ℝ → ℝ → ℝ
def Nice (f : RHS) (q : Plane) := ContDiffAt ℝ 1 (uncurry f) q

structure Sol (f : RHS) (a : ℝ) (u : ℝ → ℝ) : Prop where
  init : u 0 = a
  ode : ∀ t ∈ T, HasDerivWithinAt u (f t (u t)) T t

structure RegularSol (f : RHS) (a : ℝ) (u : ℝ → ℝ) : Prop extends Sol f a u where
  nice : ∀ t ∈ T, Nice f (t,u t)

def solve (f : RHS) (a : ℝ) : ℝ → ℝ :=
  open Classical in if h : ∃ u, RegularSol f a u then h.choose else fun _ => 0

variable {f g : RHS} {a b : ℝ} {u v : ℝ → ℝ}

lemma Sol.cont (hu : Sol f a u) : ContinuousOn u T :=
  fun t ht => (hu.ode t ht).continuousWithinAt

lemma Sol.right (hu : Sol f a u) (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt u (f t (u t)) (Ici t) t :=
  (hu.ode t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

lemma Nice.compact_lip {K : Set Plane} (hK : IsCompact K) (h : ∀ q ∈ K, Nice f q) :
    ∃ C, LipschitzOnWith C (uncurry f) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro q hq
  obtain ⟨C,U,hU,hC⟩ := ContDiffAt.exists_lipschitzOnWith (h q hq)
  exact ⟨C,U,mem_nhdsWithin_of_mem_nhds hU,hC⟩

lemma vertical_lip {K : Set Plane} {C : ℝ≥0} (h : LipschitzOnWith C (uncurry f) K) (t : ℝ) :
    LipschitzOnWith C (f t) {z | (t,z) ∈ K} := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
  simpa [Prod.dist_eq] using h.dist_le_mul (t,x) hx (t,y) hy

lemma RegularSol.unique (hu : RegularSol f a u) (hv : RegularSol f a v) : EqOn u v T := by
  let K := (fun t => (t,u t)) '' T ∪ (fun t => (t,v t)) '' T
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hu.cont)).union (isCompact_Icc.image_of_continuousOn
    (continuousOn_id.prodMk hv.cont))
  have hn : ∀ q ∈ K, Nice f q := by
    rintro _ (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact hu.nice t ht
    · exact hv.nice t ht
  obtain ⟨C,hC⟩ := Nice.compact_lip hk hn
  exact ODE_solution_unique_of_mem_Icc_right (s := fun t => {x | (t,x) ∈ K})
    (fun t _ => vertical_lip hC t) hu.cont hu.right
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) hv.cont hv.right
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) (hu.init.trans hv.init.symm)

lemma solve_spec (h : ∃ u, RegularSol f a u) : RegularSol f a (solve f a) := by
  unfold solve
  rw [dite_eq_left h]
  exact h.choose_spec

lemma RegularSol.solve_eq (hu : RegularSol f a u) : EqOn (solve f a) u T :=
  (solve_spec ⟨u,hu⟩).unique hu

def tube (u : ℝ → ℝ) (d : ℝ) : Set Plane := {q | q.1 ∈ T ∧ dist q.2 (u q.1) ≤ d}

lemma compact_tube (hc : ContinuousOn u T) (d : ℝ) : IsCompact (tube u d) := by
  have he : tube u d =
      (fun p : Plane => (p.1,u p.1+p.2)) '' (T ×ˢ Icc (-d) d) := by
    ext ⟨t,x⟩
    constructor
    · rintro ⟨ht,hd⟩
      refine ⟨(t,x-u t),⟨ht,abs_le.mp (by simpa [Real.dist_eq] using hd)⟩,?_⟩
      simp
    · rintro ⟨⟨s,y⟩,⟨hs,hy⟩,he⟩
      change (s,u s+y) = (t,x) at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨hs,by simpa [Real.dist_eq] using (abs_le.mpr hy : |y| ≤ d)⟩
  rw [he]
  apply (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
  have hm : MapsTo (Prod.fst : Plane → ℝ) (T ×ˢ Icc (-d) d) T := fun _ h => h.1
  exact continuousOn_fst.prodMk ((hc.comp continuousOn_fst hm).add continuousOn_snd)

def clip (c d x : ℝ) := max (c-d) (min x (c+d))

lemma clip_mem {d : ℝ} (hd : 0 ≤ d) (c x : ℝ) : dist (clip c d x) c ≤ d := by
  rw [Real.dist_eq,abs_le]
  unfold clip
  constructor
  · linarith [le_max_left (c-d) (min x (c+d))]
  · linarith [max_le (by linarith : c-d ≤ c+d) (min_le_right x (c+d))]

lemma clip_self {c d x : ℝ} (hx : dist x c ≤ d) : clip c d x = x := by
  rw [Real.dist_eq,abs_le] at hx
  rw [clip,min_eq_left (by linarith),max_eq_right (by linarith)]

lemma clip_lip (c d : ℝ) : LipschitzWith 1 (clip c d) := by
  unfold clip
  simpa [id_eq] using
    (LipschitzWith.const (c-d)).max (LipschitzWith.id.min (LipschitzWith.const (c+d)))


def cut (g : RHS) (u : ℝ → ℝ) (d : ℝ) (t x : ℝ) := g t (clip (u t) d x)

lemma cut_lip {C : ℝ≥0} {d : ℝ} (hd : 0 ≤ d) {t : ℝ}
    (hl : LipschitzOnWith C (g t) (closedBall (u t) d)) :
    LipschitzWith C (cut g u d t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  apply (hl.dist_le_mul _ (clip_mem hd _ x) _ (clip_mem hd _ y)).trans
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  simpa using (clip_lip (u t) d).dist_le_mul x y

lemma cut_exists {d : ℝ} (hd : 0 ≤ d) (hc : ContinuousOn u T)
    (hn : ∀ q ∈ tube u d, Nice g q) (b : ℝ) :
    ∃ v, Sol (cut g u d) b v := by
  have hk := compact_tube hc d
  obtain ⟨C,hC⟩ := Nice.compact_lip hk hn
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hC.continuousOn
  let L : ℝ≥0 := M.toNNReal
  have hmem : ∀ t ∈ T, ∀ x, (t,clip (u t) d x) ∈ tube u d :=
    fun _ ht _ => ⟨ht,clip_mem hd _ _⟩
  have hp : IsPicardLindelof (cut g u d) (⟨0,zero_T⟩ : T) b L 0 L C := by
    constructor
    · intro t ht
      have hv : LipschitzOnWith C (g t) (closedBall (u t) d) :=
        (vertical_lip hC t).mono fun _ hx => ⟨ht,hx⟩
      exact (cut_lip hd hv).lipschitzOnWith
    · intro x _
      have hp : ContinuousOn (fun t => (t,clip (u t) d x)) T := by
        unfold clip
        fun_prop
      exact hC.continuousOn.comp hp (fun t ht => hmem t ht x)
    · intro t ht x _
      exact (hM _ (hmem t ht x)).trans (Real.le_coe_toNNReal _)
    · simp
  obtain ⟨v,hv,hv'⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨v,hv,hv'⟩


end DRR.Scalar
