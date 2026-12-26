module

public import Solution.SaddleGain

/-! ### Flux bounds on each part of the passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core.Window

variable {s : Data} {z j m : ℝ → ℝ} {x y r K t : ℝ} (e : Window s z x y r K)
include e
variable (h : Jet s z x y j m)
include h

theorem flux_bound (hj : 1 ≤ j y) (ht : t ∈ Icc x y) :
    v s z t*j t ≤ K*j y := by
  have hx := left_mem_Icc.mpr e.span.le
  have hy := right_mem_Icc.mpr e.span.le
  have hh (u) (hu : u ∈ Icc x y) : Real.exp (fluxLog s z j u) = v s z u*j u :=
    Real.exp_log (mul_pos (e.speed _ hu) (h.pos _ hu))
  rcases le_total 0 (d s z t) with hd|hd
  · have ha := inc (f := fluxLog s z j) ht.2 (fun r hr => by
      have hu : r ∈ Icc x y := ⟨ht.1.trans hr.1,hr.2⟩
      exact ⟨_,h.flux_d hu,div_nonneg (hd.trans (e.div_mono ht.1 hr.1 hr.2).1)
        (e.speed _ hu).le⟩)
    have hb := Real.exp_le_exp.mpr ha
    rw [hh _ ht,hh _ hy] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (e.velocity hy) (h.pos _ hy).le)
  have ha := dec (f := fluxLog s z j) ht.1 (fun r hr => by
    have hu : r ∈ Icc x y := ⟨hr.1,hr.2.trans ht.2⟩
    exact ⟨_,h.flux_d hu,div_nonpos_of_nonpos_of_nonneg
      ((e.div_mono hr.1 hr.2 ht.2).1.trans hd) (e.speed _ hu).le⟩)
  have hb := Real.exp_le_exp.mpr ha
  rw [hh _ ht,hh _ hx,h.start,mul_one] at hb
  exact hb.trans ((e.velocity hx).trans (le_mul_of_one_le_right e.Kpos.le hj))

theorem exit_bound (ht : t ∈ Icc r y) : j y ≤ K^2*j t := by
  have hu (a) (ha : a ∈ Icc r y) : a ∈ Icc x y := ⟨e.center.1.trans ha.1,ha.2⟩
  have hk (a) (ha : a ∈ Icc r y) : 1/K ≤ k s z a :=
    e.positiveK.trans (e.mono e.center (hu a ha) ha.1)
  have hn (a) (ha : a ∈ Icc r y) : 0 < n s z a := by
    rw [← e.kv (hu a ha)]
    exact mul_pos (e.unit.trans_le (hk a ha)) (e.speed _ (hu a ha))
  have hd := dec (f := fun u => fluxLog s z j u-Real.log (n s z u)) ht.2 (fun a ha => by
    have hr : a ∈ Icc r y := ⟨ht.1.trans ha.1,ha.2⟩
    have he := hu a hr
    refine ⟨_,(h.flux_d he).sub ((e.n_d he).log (hn a hr).ne'),?_⟩
    have hv : 0 < v s z a := e.speed _ he
    have hp := hn a hr
    rw [← e.kv he] at hp ⊢
    change (u s z a+a)/v s z a-_ ≤ _
    have hs := e.unit.trans_le (hk a hr)
    field_simp
    linarith only [e.positive _ he,mul_nonpos_of_nonpos_of_nonneg (e.horiz a he) hs.le])
  have hp (a) (ha : a ∈ Icc r y) :
      Real.exp (fluxLog s z j a-Real.log (n s z a)) = j a/k s z a := by
    have hv : 0 < v s z a := e.speed _ (hu a ha)
    rw [Real.exp_sub,fluxLog,Real.exp_log (hn a ha),
      Real.exp_log (mul_pos hv (h.pos _ (hu a ha))),← e.kv (hu a ha)]
    field_simp
  have hy := right_mem_Icc.mpr e.center.2
  have hl := Real.exp_le_exp.mpr hd
  rw [hp _ hy,hp _ ht,div_le_div_iff₀ (e.unit.trans_le (hk _ hy))
    (e.unit.trans_le (hk _ ht))] at hl
  have hm := mul_le_mul_of_nonneg_left (hk _ ht) (h.pos _ (hu _ hy)).le
  have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (e.size_le (hu _ hy)).1) (h.pos _ (hu _ ht)).le
  have hx := hm.trans (hl.trans hb)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ e.Kpos] at hx
  linarith only [hx]

end DH5.Line.Core.Window
end
