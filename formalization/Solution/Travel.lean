module

public import Solution.JetIteration
public import DRR.Ports.Clock

/-! ### Real-time trajectories between sections -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def Travel (X : QuadField) (p q : Point) (d : ℝ) : Prop :=
  0 < d ∧ ∃ u, DRR.Segment X u d ∧ u 0 = p ∧ u d = q

def Via (X : QuadField) (p q : Point) (K : ℝ) : Prop :=
  ∃ d ≤ K, Travel X p q d

/-- For nearby initial values there is a positive, locally bounded travel time.
The number of turns is not specified. -/
def Route (X : QuadField) (A B : ℝ → Point) (x : ℝ) (f : ℝ → ℝ) : Prop :=
  C2 f x ∧ ∃ K, ∀ᶠ s in 𝓝 x, Via X (A s) (B (f s)) K

def line (p n : Point) (s : ℝ) := p + s • n

variable {X : QuadField} {p q r : Point} {d e K R : ℝ}

theorem Travel.trans (h : Travel X p q d) (h' : Travel X q r e) : Travel X p r (d+e) := by
  obtain ⟨hd,u,hu,hu₀,hu₁⟩ := h
  obtain ⟨he,v,hv,hv₀,hv₁⟩ := h'
  let w := fun t => if t ≤ d then u t else v (t-d)
  have hL : EqOn w u (Iic d) := fun _ ht => ite_eq_left ht
  have hR : EqOn w (fun t => v (t-d)) (Ici d) := by
    intro t ht
    rcases (show d ≤ t from ht).eq_or_lt with rfl | h
    · simp [w,hu₁,hv₀]
    exact ite_eq_right h.not_ge
  have hv' (t : ℝ) (ht : t ∈ Icc d (d+e)) :
      HasDerivAt (fun s => v (s-d)) (X.eval (v (t-d))) t := by
    have hm : t-d ∈ Icc 0 e := ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2]⟩
    exact (hv _ hm).comp_sub_const _ _
  refine ⟨by positivity,w,?_,(hL hd.le).trans hu₀,?_⟩
  · intro t ht
    rcases lt_trichotomy t d with hl|rfl|hr
    · rw [hL hl.le]
      exact (hu t ⟨ht.1,hl.le⟩).congr_of_eventuallyEq
        (eventually_of_mem (Iic_mem_nhds hl) fun _ hs => hL hs)
    · have h₁ := hu t (right_mem_Icc.mpr hd.le)
      have h₂ := hv' t (left_mem_Icc.mpr (le_add_of_nonneg_right he.le))
      rw [← hL le_rfl] at h₁
      rw [← show w t = v (t-t) from hR le_rfl] at h₂
      exact ((h₁.hasDerivWithinAt.congr hL (hL le_rfl)).union
        (h₂.hasDerivWithinAt.congr hR (hR le_rfl))).hasDerivAt (by simp)
    rw [show w t = v (t-d) from hR hr.le]
    exact (hv' t ⟨hr.le,ht.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Ici_mem_nhds hr) fun _ hs => hR hs)
  exact (hR (le_add_of_nonneg_right he.le)).trans (by simp [hv₁])

theorem Travel.tail (h : Travel X p q d) (h' : Travel X p r e) (he : e < d) :
    Travel X r q (d-e) := by
  obtain ⟨hd,u,hu,hu₀,hu₁⟩ := h
  obtain ⟨ht,v,hv,hv₀,hv₁⟩ := h'
  have h₀ := hu.unique hv (hu₀.trans hv₀.symm) (show e ∈ Icc 0 d from ⟨ht.le,he.le⟩)
    (right_mem_Icc.mpr ht.le)
  refine ⟨sub_pos.mpr he,fun s => u (s+e),?_,by simp only [zero_add,h₀,hv₁],by simp only [sub_add_cancel,hu₁]⟩
  intro t h
  exact (hu (t+e) ⟨by linarith only [h.1,ht],by linarith only [h.2]⟩).comp_add_const _ _

theorem Travel.unique (h : Travel X p q d) (h' : Travel X p r d) : q = r := by
  obtain ⟨hd,u,hu,hu₀,hu₁⟩ := h
  obtain ⟨_,v,hv,hv₀,hv₁⟩ := h'
  rw [← hu₁,← hv₁]
  exact hu.unique hv (hu₀.trans hv₀.symm) (right_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le)

theorem Travel.reverse (h : Travel X p q d) : Travel ((-1:ℝ) • X) q p d := by
  obtain ⟨hd,u,hu,hu₀,hu₁⟩ := h
  exact ⟨hd,_,hu.reverse,by simpa,by simpa⟩

theorem Via.trans (h : Via X p q K) (h' : Via X q r R) : Via X p r (K+R) := by
  obtain ⟨_,hd,he⟩ := h
  obtain ⟨_,hd',he'⟩ := h'
  exact ⟨_,add_le_add hd hd',he.trans he'⟩

theorem Via.reverse (h : Via X p q K) : Via ((-1:ℝ) • X) q p K := by
  obtain ⟨_,hd,he⟩ := h
  exact ⟨_,hd,he.reverse⟩

namespace Route
variable {A B D : ℝ → Point} {x : ℝ} {f g : ℝ → ℝ}

theorem comp (h' : Route X B D (f x) g) (h : Route X A B x f) :
    Route X A D x (g ∘ f) := by
  obtain ⟨hf,K,hK⟩ := h
  obtain ⟨hg,R,hR⟩ := h'
  exact ⟨hg.comp x hf,K+R,(hK.and (hf.continuousAt.eventually hR)).mono
    fun _ hh => hh.1.trans hh.2⟩

theorem inverse (h : Route X A B x f) (hi : Inverse f g x) :
    Route ((-1:ℝ) • X) B A (f x) g := by
  obtain ⟨_,K,hK⟩ := h
  have ht : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa only [hi.inv] using hi.rev.continuousAt.tendsto
  refine ⟨hi.rev,K,?_⟩
  filter_upwards [ht.eventually hK,hi.right] with s hs he
  rw [he] at hs
  exact hs.reverse

theorem reparam (h : Route X A B x f) {A' B' : ℝ → Point} {y : ℝ} {u : ℝ → ℝ}
    (hg : C2 g y) (he : g y = x) (hu : C2 u y)
    (ha : ∀ᶠ t in 𝓝 y, A' t = A (g t)) (hb : ∀ᶠ t in 𝓝 y, B' (u t) = B (f (g t))) :
    Route X A' B' y u := by
  obtain ⟨_,K,hK⟩ := h
  have ht : Tendsto g (𝓝 y) (𝓝 x) := he ▸ hg.continuousAt.tendsto
  refine ⟨hu,K,?_⟩
  filter_upwards [ht.eventually hK,ha,hb] with t hh h₁ h₂
  rwa [h₁,h₂]

end Route
end DH5
end
