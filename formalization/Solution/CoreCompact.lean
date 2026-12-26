module

public import Solution.CoreBounds

/-! ### Local control of height and slope along the entire parameter sequence -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Core

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {K : ℝ} (e : Along p Γ c)
include e

theorem Along.block (hk : 1000000 ≤ K) :
    ∀ᶠ i in atTop, Block (data (p i) (c i)) K := by
  have hb := e.Bsmall.abs.mul_const K
  have hc := e.Csmall.abs.mul_const (cap K)
  rw [abs_zero,zero_mul] at hb hc
  filter_upwards [e.scales,e.lim.quad.abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1),
    e.lim.normal.eventually_const_lt (by norm_num : (3:ℝ)/4 < 1),
    hb.eventually_lt_const (by norm_num : (0:ℝ)<1/8),
    hc.eventually_lt_const (by norm_num : (0:ℝ)<1/8)] with i hi hp hf hb' hc'
  obtain ⟨h₁,h₂,h₃,_⟩ := Core.norm hi
  exact ⟨hk,hp.le,h₁,h₂,h₃,hf.le,hb'.le,hc'.le⟩

theorem Along.bounded (hk : 1000000 ≤ K) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (-K) K, At (p i) (c i) (Γ i) t ∧
      graph (p i) (c i) (Γ i) t ≤ cap K := by
  filter_upwards [e.block hk,e.central K,e.initial hk] with i hi ht ha
  exact fun t h => ⟨ht t h,hi.bound ht ha h⟩

def ceiling (K : ℝ) := cap (max K incoming + 1)

theorem Along.compact (K : ℝ) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (-K) K, At (p i) (c i) (Γ i) t ∧
      |graph (p i) (c i) (Γ i) t| ≤ ceiling K ∧
      |F (data (p i) (c i)) t (graph (p i) (c i) (Γ i) t)| ≤ ceiling K := by
  let R := max K incoming
  have h₁ : 1000000 ≤ R+1 := (le_max_right K incoming).trans (le_add_of_nonneg_right one_pos.le)
  have h₂ : K ≤ R := le_max_left _ _
  filter_upwards [e.bounded h₁] with i hi
  intro t ht
  obtain ⟨ha,hb⟩ := hi t (by constructor <;> linarith only [h₂,ht.1,ht.2])
  exact ⟨ha,(abs_of_pos ha.pos).trans_le hb,Core.slope hi
    ⟨(neg_le_neg h₂).trans ht.1,ht.2.trans h₂⟩⟩

theorem Along.control {ι : Type} {l : Filter ι} {n : ι → ℕ} {t : ι → ℝ} {r : ℝ}
    (hn : Tendsto n l atTop) (ht : Tendsto t l (𝓝 r)) :
    ∀ᶠ j in l, At (p (n j)) (c (n j)) (Γ (n j)) (t j) ∧
      |graph (p (n j)) (c (n j)) (Γ (n j)) (t j)| ≤ ceiling (|r|+1) ∧
      |F (data (p (n j)) (c (n j))) (t j) (graph (p (n j)) (c (n j)) (Γ (n j)) (t j))| ≤
        ceiling (|r|+1) := by
  filter_upwards [hn.eventually (e.compact (|r|+1)),ht.abs.eventually_lt_const
    (lt_add_one _)] with _ hi hh
  exact hi _ (abs_le.mp hh.le)

theorem Along.height_limit {ι : Type} {l : Ultrafilter ι} {n : ι → ℕ} {t : ι → ℝ} {r : ℝ}
    (hn : Tendsto n l atTop) (ht : Tendsto t l (𝓝 r)) :
    ∃ y, Tendsto (fun i => graph (p (n i)) (c (n i)) (Γ (n i)) (t i)) l (𝓝 y) :=
  finite_limit ((e.control hn ht).mono fun _ hi => hi.2.1)

theorem Along.slope_limit {ι : Type} {l : Ultrafilter ι} {n : ι → ℕ} {t : ι → ℝ} {r : ℝ}
    (hn : Tendsto n l atTop) (ht : Tendsto t l (𝓝 r)) :
    ∃ y, Tendsto (fun i => F (data (p (n i)) (c (n i))) (t i)
      (graph (p (n i)) (c (n i)) (Γ (n i)) (t i))) l (𝓝 y) :=
  finite_limit ((e.control hn ht).mono fun _ hi => hi.2.2)

end DH5.Line
end
