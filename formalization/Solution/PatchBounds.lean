module

public import Solution.Patch

/-! ### Spatial control on the projected velocity in a shrinking neighborhood -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

def Tiny (B : ℝ → ℝ) (x b : ℝ) :=
  ∀ r, |r-x| ≤ b → ContDiffAt ℝ 3 B r ∧ |deriv B r| ≤ 1/32 ∧
    |dd B r| ≤ 1/2 ∧ |deriv (dd B) r| ≤ 1

theorem Tiny.model {B : ℝ → ℝ} {x y b : ℝ} (h : Tiny B x b) (hy : |y-x| ≤ b) :
    ContDiffAt ℝ 1 B y ∧ HasDerivAt B (deriv B y) y ∧ HasDerivAt (deriv B) (dd B y) y ∧
      |deriv B y| ≤ 1/32 ∧ |dd B y| ≤ 1/2 ∧ |dd B y-dd B x| ≤ |y-x| := by
  obtain ⟨hc,he,hf,_⟩ := h y hy
  have hc' : C2 B y := hc.of_le (by norm_num)
  refine ⟨hc.of_le (by norm_num),hc'.d,hc'.dd,he,hf,?_⟩
  suffices |dd B y-dd B x| ≤ 1*|y-x| by simpa
  apply spatial (D := deriv (dd B)) _ hy
  intro s hs
  obtain ⟨hg,_,_,hh⟩ := h s hs
  have hd : C2 (deriv B) s := hg.derivWithin (by norm_num)
  exact ⟨hd.dd,hh⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} {L : Law E} {k₀ : E} {p : ι → E}
  {b x : ι → ℝ} {B : ι → ℝ → ℝ}

theorem local_tiny (hl : ContDiffAt ℝ 4 (uncurry L) ((k₀,0),0))
    (hz : ∀ r, L (k₀,0) r = 0) (hp : Tendsto p l (𝓝 k₀)) (hb : Tendsto b l (𝓝 0))
    (he : ∀ᶠ i in l, ∀ r, B i (x i+r) = L (p i,0) r) :
    ∀ᶠ i in l, Tiny (B i) (x i) (b i) := by
  apply (choices_iff (P := fun i (r : ℝ) => |r-x i| ≤ b i) (Q := fun z =>
    ContDiffAt ℝ 3 (B z.1) z.2 ∧ |deriv (B z.1) z.2| ≤ 1/32 ∧
    |dd (B z.1) z.2| ≤ 1/2 ∧ |deriv (dd (B z.1)) z.2| ≤ 1)).mp
  let m := choices l (fun i (r : ℝ) => |r-x i| ≤ b i)
  have hs : Tendsto (@Prod.fst ι ℝ) m l := choices_fst
  have ht : Tendsto (fun z : ι × ℝ => z.2-x z.1) m (𝓝 0) :=
    abs_bound_zero (hb.comp hs) choices_prop
  have hk := ((hp.comp hs).prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))).prodMk_nhds ht
  have h₁ := partial_smooth (n := 3) hl
  have h₂ := partial_smooth (n := 2) h₁
  have h₃ := partial_smooth (n := 1) h₂
  have t₁ := (h₁.continuousAt.tendsto.comp hk).abs
  have t₂ := (h₂.continuousAt.tendsto.comp hk).abs
  have t₃ := (h₃.continuousAt.tendsto.comp hk).abs
  have hzero : L (k₀,0) = fun _ => 0 := funext hz
  simp only [uncurry_apply_pair,part,hzero,deriv_const',abs_zero] at t₁ t₂ t₃
  filter_upwards [hk.eventually (hl.eventually (by simp)),hs.eventually he,
    t₁.eventually_lt_const (by norm_num : (0:ℝ) < 1/32),
    t₂.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),t₃.eventually_lt_const one_pos]
    with z h₀ he' r₁ r₂ r₃
  let i := z.1
  let r := z.2
  have hc : ContDiffAt ℝ 4 (L (p i,0)) (r-x i) := on_slice h₀
  have he₀ : L (p i,0) = fun s => B i (x i+s) := (funext he').symm
  change |deriv (L (p i,0)) (r-x i)| < 1/32 at r₁
  change |deriv (deriv (L (p i,0))) (r-x i)| < 1/2 at r₂
  change |deriv (deriv (deriv (L (p i,0)))) (r-x i)| < 1 at r₃
  rw [he₀,deriv_comp_const_add,add_sub_cancel] at r₁
  rw [he₀,funext (deriv_comp_const_add _ _),deriv_comp_const_add,add_sub_cancel] at r₂
  rw [he₀,funext (deriv_comp_const_add _ _),funext (deriv_comp_const_add _ _),
    deriv_comp_const_add,add_sub_cancel] at r₃
  refine ⟨?_,r₁.le,r₂.le,r₃.le⟩
  have hb' : B i = L (p i,0) ∘ (fun s => s - x i) := by
    funext s; simp only [comp_apply,he₀,add_sub_cancel]
  change ContDiffAt ℝ 3 (B i) r
  rw [hb']
  exact (hc.of_le (by norm_num : (3:WithTop ℕ∞) ≤ 4)).comp r (f := fun s => s-x i) (by fun_prop)

end DH5.Track
end
