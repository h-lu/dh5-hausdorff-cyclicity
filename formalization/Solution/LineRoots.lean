module

public import Solution.LinePolynomials

/-! ### Simple roots in each endpoint regime -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
open Chart

def GSimple (p : Params) (r : ℝ) : Prop :=
  G p r = 0 ∧ 0 < gp p r ∧ (∀ t, G p t = 0 → t = r) ∧
  0 < 4 * deriv (G p) r * p.δ - (iteratedDeriv 2 (G p) r / 2)^2 ∧ 0 < D p r

def LSimple (p : Params) (r : ℝ) : Prop :=
  |r-1| < 1/4 ∧ L p r = 0 ∧ deriv (L p) r ≠ 0 ∧
    (∀ t, |t-1| < 1/4 → L p t = 0 → t = r) ∧ 0 < D p r

namespace Sequence
variable {p : ℕ → Params} {C : ℕ → Orbit} {q : ℝ} {c : ℕ → ℝ} {x : ℝ}

theorem lim_D (h : Sequence p C q) (hq : q = 0 ∨ q = 1) (hc : Tendsto c atTop (𝓝 x)) :
    Tendsto (fun i => D (p i) (c i)) atTop (𝓝 (q+x)) := by
  obtain ⟨_,ha,hδ⟩ := h.limit hq
  simp_rw [D_eq]
  simpa using! (h.coeff.add (((ha.const_mul 2).const_add 1).mul hc)).add
    ((hδ.const_mul 2).mul (hc.pow 2))

theorem lim_gp (h : Sequence p C q) (hq : q = 0 ∨ q = 1) (hc : Tendsto c atTop (𝓝 x)) :
    Tendsto (fun i => gp (p i) (c i)) atTop (𝓝 q) := by
  obtain ⟨_,ha,hδ⟩ := h.limit hq
  simpa [gp] using! (h.coeff.add ((ha.const_mul 2).mul hc)).add
    ((hδ.const_mul 3).mul (hc.pow 2))

theorem root_G (h : Sequence p C 1) :
    ∃ c, Tendsto c atTop (𝓝 (0:ℝ)) ∧ ∀ᶠ i in atTop, GSimple (p i) (c i) := by
  obtain ⟨ha,hc,hd⟩ := h.limit (Or.inr rfl)
  obtain ⟨r,hr,he⟩ := cubic.root (f := fun i => G (p i))
    (fun i s => rfl) (x := 0) (by simpa only [neg_zero] using ha) h.coeff hc hd (by norm_num)
  have hgp := h.lim_gp (Or.inr rfl) hr
  have hD := h.lim_D (Or.inr rfl) hr
  refine ⟨r,hr,?_⟩
  filter_upwards [he,h.roots.1,h.roots.2 1 one_pos,hgp.eventually_const_lt one_pos,
    hD.eventually_const_lt (by norm_num : (0:ℝ) < 1+0)] with i hi hj hk hl hm
  have hu : ∀ t, G (p i) t = 0 → t = r i := fun t ht => hi.2.2 t (hk.2.slope_G ht) ht
  exact ⟨hi.1,hl,hu,disc_G hj.1 hi.1 hl hu,hm⟩

theorem root_H (h : Sequence p C 0) :
    ∃ c, Tendsto c atTop (𝓝 (0:ℝ)) ∧ ∀ᶠ i in atTop, H (p i) (c i) = 0 ∧
      deriv (H (p i)) (c i) ≠ 0 ∧ ∀ t, H (p i) t = 0 → t = c i := by
  obtain ⟨ha,hc,hd⟩ := h.limit (Or.inl rfl)
  have he := h.norm.2.1.pow 2
  have hb := ((tendsto_const_nhds (x := (1:ℝ))).sub h.coeff).add (he.mul ha)
  have hf := ((he.mul h.coeff).sub hd).sub hc
  have hg := (he.sub hd).add (he.mul hc)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,
    sub_zero,add_zero] at hb hf hg
  obtain ⟨r,hr,hu⟩ := cubic.root (fun i => H_cubic (p i)) ha.neg hb hf hg (by norm_num)
  refine ⟨r,hr,?_⟩
  filter_upwards [hu,h.roots.2 1 one_pos] with i hi hj
  exact ⟨hi.1,hi.2.1,fun t ht => hi.2.2 t (hj.2.slope_H ht) ht⟩

theorem root_L (h : Sequence p C 0) :
    ∃ c, Tendsto c atTop (𝓝 (1:ℝ)) ∧ ∀ᶠ i in atTop, LSimple (p i) (c i) := by
  obtain ⟨_,hc,hd⟩ := h.limit (Or.inl rfl)
  have he := h.norm.2.1.pow 2
  have ha := (h.coeff.sub_const 1).sub hc
  have hb := (((hc.const_mul 2).const_add 1).sub hd).add (he.mul h.coeff)
  have hf := (he.mul hc).add (hd.const_mul 2)
  have hg := he.mul hd
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_sub,
    sub_zero,add_zero] at ha hb hf hg
  obtain ⟨r,hr,hu⟩ := cubic.root (fun i => neg_L_eq (p i)) ha hb hf hg (by norm_num)
  have hD := h.lim_D (Or.inl rfl) hr
  have ht := (hr.sub_const 1).abs
  rw [sub_self,abs_zero] at ht
  refine ⟨r,hr,?_⟩
  filter_upwards [hu,hD.eventually_const_lt (by norm_num : (0:ℝ) < 0+1),
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with i hi hj hk
  refine ⟨hk,neg_eq_zero.mp hi.1,?_,fun t ht he => ?_,hj⟩
  · have hv := hi.2.1
    change deriv (-(L (p i))) (r i) ≠ 0 at hv
    simpa using hv
  apply hi.2.2 t _ (neg_eq_zero.mpr he)
  obtain ⟨ht₁,ht₂⟩ := abs_lt.mp ht
  rw [abs_le]; constructor <;> linarith only [ht₁,ht₂]

end Sequence
end DH5
end
