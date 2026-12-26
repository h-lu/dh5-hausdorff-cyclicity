module

public import Solution.ProfileSmall

/-! ### Closure of the supporting equations under bounded pointwise convergence -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem form_cont : Continuous (fun q : Point × Point => form q.1 q.2) := by
  unfold form; fun_prop

namespace Profile
variable {ι : Type*} {l : Ultrafilter ι} {m : Point} {Y : ι → QuadField}
    {X : QuadField} {σ : ℝ} {r : ι → Point → ℝ} {R : Point → ℝ}

structure Closed (X : QuadField) (m : Point) (σ : ℝ) (R : Point → ℝ)  : Prop extends Profile X m R where
  small : SmallRadius R
  sign : ∀ v, v ≠ 0 → 0 ≤ σ * ang X m R v

theorem subsequence
    (h : ∀ᶠ i in l, Profile (Y i) m (r i) ∧ SmallRadius (r i)) :
    ∃ R : Point → ℝ, ∀ v, Tendsto (fun i => r i v) l (𝓝 (R v)) := by
  have H (v : Point) := finite_limit (f := fun i => r i v)
    (h.mono fun _ hi => hi.2.abs_bound hi.1 v)
  exact Classical.axiomOfChoice H

theorem support_limit (hy : Tendsto Y l (𝓝 X))
    (h : ∀ᶠ i in l, Profile (Y i) m (r i) ∧ SmallRadius (r i))
    (ht : ∀ v, Tendsto (fun i => r i v) l (𝓝 (R v))) (v : Point) :
    ∃ n, form n v = R v ∧ (∀ u, form n u ≤ R u) ∧ form n (vel X m R v) = 0 := by
  obtain ⟨n,hn⟩ := select_tail (h.mono fun _ h => h.1.support v)
  obtain ⟨a,ha⟩ := finite_limit (f := fun i => (n i).1)
    ((h.and hn).mono fun _ hi => (hi.1.1.bound hi.2.2.1).1.trans hi.1.2.1)
  obtain ⟨b,hb⟩ := finite_limit (f := fun i => (n i).2)
    ((h.and hn).mono fun _ hi => (hi.1.1.bound hi.2.2.1).2.trans hi.1.2.1)
  have hc : Tendsto n l (𝓝 (a,b)) := ha.prodMk_nhds hb
  have hf (u : Point) : Tendsto (fun i => form (n i) u) l (𝓝 (form (a,b) u)) :=
    (form_cont.tendsto _).comp (hc.prodMk_nhds tendsto_const_nhds)
  have hv := (lifted_cont.tendsto (X,m,v,R v)).comp (hy.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (ht v))))
  exact ⟨(a,b),tendsto_nhds_unique_of_eventuallyEq (hf v) (ht v) (hn.mono fun _ h => h.1),
    fun u => le_of_tendsto_of_tendsto (hf u) (ht u) (hn.mono fun _ h => h.2.1 u),
    tendsto_nhds_unique_of_eventuallyEq ((form_cont.tendsto _).comp (hc.prodMk_nhds hv))
      tendsto_const_nhds (hn.mono fun _ h => h.2.2)⟩

theorem limit (hy : Tendsto Y l (𝓝 X))
    (h : ∀ᶠ i in l, (Profile (Y i) m (r i) ∧ SmallRadius (r i)) ∧ Full (Y i) m σ (r i))
    (ht : ∀ v, Tendsto (fun i => r i v) l (𝓝 (R v))) : Closed X m σ R := by
  refine ⟨⟨fun v => ge_of_tendsto (ht v) (h.mono fun _ hi => hi.1.1.nn v),
    tendsto_nhds_unique_of_eventuallyEq (ht 0) tendsto_const_nhds (h.mono fun _ hi => hi.1.1.origin),
    fun a ha v => tendsto_nhds_unique_of_eventuallyEq (ht _) ((ht v).const_mul a)
      (h.mono fun _ hi => hi.1.1.hom a ha v), support_limit hy (h.mono fun _ hi => hi.1) ht⟩,
      ⟨?_,ge_of_tendsto (ht down) (h.mono fun _ hi => hi.1.2.2)⟩,?_⟩
  · have hs : Tendsto (fun i => size (r i)) l (𝓝 (size R)) :=
      (((ht _).add (ht _)).add (ht _)).add (ht _)
    exact le_of_tendsto hs (h.mono fun _ hi => hi.1.2.1)
  intro v hv
  have he := (lifted_cont.tendsto (X,m,v,R v)).comp (hy.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (ht v))))
  exact ge_of_tendsto (((det_cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds he)).const_mul σ)
    (h.mono fun i hi => (hi.2 _ hv).2.le)
end Profile

end DH5
end
