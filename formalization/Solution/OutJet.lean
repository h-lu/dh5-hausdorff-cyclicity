module

public import Solution.OutVariation

/-! ### Endpoint velocities and moving-section curvature on departure -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Outward

open Lane

def partialR (q : Data) (t w : ℝ) :=
  (-H₁ q t-Vr q t w*((w-Lane.H q t)/V q t w))/V q t w + dm t*w
def correction (q : Data) (t w d a : ℝ) :=
  G q t w - (partialR q t w + G q t w*d-a)/(F q t w-d)
def jump (p : Params) (c ω b : ℝ) :=
  F (coeff p c 1) b (slant ω (h p c) b)-slope ω (h p c) b
def error (p : Params) (c ω b : ℝ) :=
  correction (coeff p c 1) b (slant ω (h p c) b) (slope ω (h p c) b) (accel ω (h p c) b)

variable {q : Data} {ω t w u : ℝ}

theorem total_d {J J₁ : ℝ → ℝ} {d a : ℝ}
    (hv : 0 < V q t (J t)) (h₁ : HasDerivAt J d t) (h₂ : HasDerivAt J₁ a t) :
    HasDerivAt (fun r => F q r (J r)-J₁ r)
      (partialR q t (J t)+G q t (J t)*d-a) t := by
  have hd : HasDerivAt (fun r => V q r (J r)) (Vr q t (J t)*1+Vw q t (J t)*d) t :=
    V_d q (hasDerivAt_id' t) h₁
  convert! (((h₁.sub (H_d q t)).div hd hv.ne').sub ((l_d t).mul h₁)).sub h₂ using 1
  simp only [partialR,G,Pi.sub_apply]
  field_simp; ring

theorem Band.radial (e : Band q ω t w) (he : Thin q u (tol ω) t) :
    |partialR q t w| ≤ 4000/ω := by
  have hm := (he.basic.Q t).2.1.trans (mul_le_mul_of_nonneg_left (dm_range t).2.1
    (by norm_num))
  have hn := (he.basic.R t).2.1.trans (mul_le_mul_of_nonneg_left (dm_range t).2.1
    (by norm_num))
  have hv : |Vr q t w| ≤ 90 := by
    rw [Vr]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_of_pos e.wp,abs_mul,abs_of_nonneg (sq_nonneg w)]
    linarith only [he.P.2.1,he.size,mul_le_mul hm e.height.2 e.wp.le (by norm_num),
      mul_le_mul hn (pow_le_pow_left₀ e.wp.le e.height.2 2) (sq_nonneg _) (by norm_num)]
  have hs := abs_le.mpr (show -(5:ℝ) ≤ (w-Lane.H q t)/V q t w ∧
    (w-Lane.H q t)/V q t w ≤ 5 from ⟨by linarith only [e.slice.1],e.slice.2⟩)
  have hh : |-H₁ q t-Vr q t w*((w-Lane.H q t)/V q t w)| ≤ 451 := by
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul]
    have ht := pow_le_pow_left₀ he.eta.le he.size 2
    linarith only [he.H.2,ht,mul_le_mul hv hs (abs_nonneg _) (by norm_num)]
  rw [partialR]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos e.speed,abs_mul,abs_of_nonneg (dm_range t).1,abs_of_pos e.wp]
  have h₁ : dm t*w ≤ 4 := (mul_le_of_le_one_left e.wp.le (dm_range t).2.1).trans e.height.2
  apply (add_le_add (div_le_div_of_nonneg_right hh e.speed.le) h₁).trans
  have hp := e.pos
  have ho := e.tiny
  unfold Lane.tiny at ho
  have hv' := e.speed
  field_simp
  linarith only [e.lower.1,e.height.1,mul_le_mul_of_nonneg_right ho hv'.le,hv']

theorem Band.entrance (e : Band q ω t ω) (he : Thin q u (tol ω) t) :
    |correction q t ω 0 0| ≤ 3+20000/ω := by
  have hh := (e.launch rfl).1
  have hg := e.damping
  rw [correction,mul_zero,add_zero,sub_zero,sub_zero]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos ((by norm_num : (0:ℝ)<1/5).trans_le hh)]
  refine add_le_add (abs_le.mpr ⟨hg.1,by linarith only [hg.2,ml t]⟩) ?_
  apply (div_le_div₀ (by have := e.pos; positivity) (e.radial he) (by norm_num) hh).trans
  exact le_of_eq (by ring)

end DH5.Line.Outward
end
