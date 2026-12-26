module

public import Solution.OutReturn
public import Solution.SkyComplete

/-! ### Transfer from either right section to the left cut -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

open Lane
structure Roof (p : Params) (c : ℝ) (Γ : Orbit) (M : ℝ) (Z : ℝ → Point) (x : ℝ)
    (f : ℝ → ℝ) : Prop where
  route : Route (normalField p) Z (cut p c (-1) M) x f
  endpoint : f x = place p c Γ (-1) M
  nz : deriv f x ≠ 0

variable {p : Params} {c M x : ℝ} {Γ : Orbit} {Z Y : ℝ → Point} {f g : ℝ → ℝ}
theorem Roof.pre (e : Roof p c Γ M Y (f x) g)
    (a : Route (normalField p) Z Y x f) (hn : deriv f x ≠ 0) :
    Roof p c Γ M Z x (g ∘ f) ∧ deriv (g ∘ f) x = deriv g (f x)*deriv f x ∧
    bend (g ∘ f) x = bend g (f x)*deriv f x+bend f x :=
  ⟨⟨e.route.comp a,e.endpoint,by rw [d_comp e.route.1 a.1]; exact mul_ne_zero e.nz hn⟩,
    d_comp e.route.1 a.1,bend_comp e.route.1 a.1 e.nz hn⟩

variable {P : ℕ → Params} {Ω : ℕ → Orbit} {r a : ℕ → ℝ} {l : Ultrafilter ℕ}
    {M R : ℝ} {b A H : ℝ} {Z k : ℝ → ℝ}

theorem Along.roof (e : Along P Ω r) (hm : 4 ≤ M) :
    ∀ᶠ i in atTop, Roof (P i) (r i) (Ω i) M (cut (P i) (r i) 1 M)
      (loc P r Ω 1 M i) (rise P r M i) := by
  obtain ⟨δ,hδ,hh⟩ := e.right_pos hm
  filter_upwards [e.simple,hh,(e.enormous hm).eventually (eventually_gt_atTop 0)]
    with i hi hj hk
  have ht := up_link hi (e.seq.orbit i) (by linarith only [hm]) (hδ.trans_le hj) hk
  exact ⟨ht.1,ht.2.1,ht.2.2.1.ne'⟩

namespace Outward

theorem sloped_eq : sloped p c M⁻¹ = cut p c 1 M := by
  funext t; simp only [sloped,cut,one_mul]

theorem Port.join (e : Port l P r Ω M R) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in l, let t := finish P r Ω M i
      let g := rise P r M i
      Roof (P i) (r i) (Ω i) M (sloped (P i) (r i) M⁻¹) t g ∧
      1/2 ≤ deriv g t ∧ deriv g t ≤ 1+δ ∧ |bend g t| ≤ 1 := by
  have ht := e.seq.up_plain e.big
  have hb := ht.2.abs
  rw [abs_zero] at hb
  apply Eventually.filter_mono e.le
  filter_upwards [e.seq.roof e.big, ht.1.eventually_const_lt (by norm_num : (1:ℝ)/2<1),
    ht.1.eventually_lt_const (lt_add_of_pos_right 1 hd),hb.eventually_lt_const one_pos]
    with i hi hj hk hq
  exact ⟨by rw [sloped_eq]; exact hi,hj.le,hk.le,hq.le⟩

theorem rescale (hp : 0 < unit p c) {K : ℝ} (hk : 0 < K) (w : ℝ) :
    Core.point p c K w =
      point p c 1 (Real.log (unit p c*K)) ((1+unit p c*K)/K^2*w) := by
  rw [Core.point,point,ρ_eq,Real.exp_log (mul_pos hp hk),one_mul]
  congr 2
  field_simp

theorem linear (d x : ℝ) :
    C2 (fun t => d*t) x ∧ deriv (fun t => d*t) x = d ∧ bend (fun t => d*t) x = 0 := by
  have hd : deriv (fun t => d*t) = fun _ => d := by
    funext t; simp
  refine ⟨by unfold C2; fun_prop,congrFun hd x,?_⟩
  simp [bend,dd,hd]

end Outward

end DH5.Line
end
