module

public import Solution.UpperShift

/-! ### The estimate at the field-dependent root -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Guide.Ready

open Chart Track Infinity

variable {p : Params} {c : ℝ} {C : Orbit} {u : Cuts} (r : Ready p c C u)
include r

theorem closing (t : ℝ) (ht : 0 ≤ t) :
    |high p c 0 - high p c (Ht C u t)| ≤ Track.decay (width C u) t := by
  have hc := r.pos
  have hj := r.hj
  have hh := r.height_le ht
  rw [high,high,show -(1+(0:ℝ)/J p c)/c - -(1+Ht C u t/J p c)/c =
    Ht C u t / (J p c*c) by ring,abs_div,abs_of_pos (mul_pos hj hc),div_le_iff₀ (mul_pos hj hc)]
  apply hh.trans
  unfold Track.decay
  have hk := mul_le_mul r.j_range.1 r.c_range.1 (by norm_num) r.hj.le
  linarith only [mul_le_mul_of_nonneg_left r.slim (mul_nonneg r.width_pos.le (Real.exp_pos (-t/4)).le),
    mul_le_mul_of_nonneg_left hk (mul_nonneg r.width_pos.le (Real.exp_pos (-t/4)).le),
    mul_pos r.width_pos (Real.exp_pos (-t/4))]

theorem transport :
    |d p c C u-e p c u| ≤ 16*width C u*(3*|e p c u|+1024*|G p c|) := by
  let A := fun t => u.top.x t-high p c (Ht C u t)
  let B := fun t => u.top.y t-limitPoint p c
  have he : A 0 = d p c C u := by simp [A,d,r.joined.front.arc.initial,Ht,Upper.height]
  have tr := r.joined.front.transit
  have hx : u.top.x (Time C u) = 1 := r.joined.front.arc.terminal
  have hy : u.top.y (Time C u) = 1 := tr.last.trans hx
  have hs : u.top.y 0 < u.top.y (Time C u) := by
    rw [hy]; exact r.joined.estimate.location.2.trans (by norm_num)
  rw [← he]
  change |A 0 - B 0| ≤ 16*width C u*(3*|B 0|+1024*|G p c|)
  apply Shift.bound (k := fun t => R p c (u.top.x t) (Ht C u t))
    (j := fun t => R p c (u.top.y t) 0)
    (f := fun t => Y p c (u.top.x t) (Ht C u t))
    (g := fun t => Y p c (u.top.y t) 0) (T := Time C u)
  refine ⟨tr.time.le,r.width_pos,?_,?_,fun _ ht => (r.field _ ht).small,?_,
    fun _ ht => (r.field _ ht).errors,?_,?_⟩
  · intro t ht
    have h₁ := (r.joined.front.arc.coord t ht).2
    exact upper_ode r.root r.pos
      (show 0 < Upper.f p (u.top.x t) (Ht C u t) from h₁.1).ne' h₁.2.2
  · intro t ht
    unfold B
    rw [← r.model ht]
    exact (tr.ode t ht).sub_const _
  · intro t ht
    unfold B
    rw [← r.model ht]
    exact ⟨sub_le_sub_right (tr.range hs _ ht).1 _,tr.covers hs t ht⟩
  · unfold B limitPoint high
    rw [hy,zero_div,add_zero,neg_div]
    linarith only [div_pos one_pos r.pos]
  unfold A B
  rw [hy,hx,sub_sub_sub_cancel_left]
  exact r.closing _ tr.time.le

theorem projected :
    |e p c u| ≤ 2*d p c C u + |G p c| := by
  have hh := mul_le_mul_of_nonneg_right r.slim
    (by positivity : 0 ≤ 3*|e p c u|+1024*|G p c|)
  have ha := (abs_sub_abs_le_abs_sub (e p c u) (d p c C u)).trans
    ((abs_sub_comm _ _).le.trans r.transport)
  rw [abs_of_pos r.d_pos] at ha
  linarith only [hh,ha,r.d_pos,abs_nonneg (G p c)]

theorem real_gap : |u.r-c| ≤ 4*|e p c u| := by
  have hh : u.r-c = (u.r*c)*e p c u := by
    have ht := (r.joined.estimate.location.2.trans (by norm_num : (-1:ℝ)/2<0)).ne
    have hc := r.pos
    unfold e limitPoint high Cuts.r Upper.r Track.Shot.pos
    unfold Track.Shot.pos at ht
    field_simp; ring
  rw [hh,abs_mul,abs_of_pos (mul_pos r.joined.ends.r_pos r.pos)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul r.joined.range.2 r.c_range.2 r.pos.le (by norm_num)).trans (by norm_num))
    (abs_nonneg _)

theorem flat {z m : ℝ → ℝ} (h : Compared p C u z m) :
    |G p c| ≤ 2*Bottom.factor p := by
  have h₁ := r.end_bound h.bottom h.toMiddle.input
  have h₂ := r.real_gap.trans (mul_le_mul_of_nonneg_left r.projected (by norm_num))
  have ha := r.ha
  have hb : |G p c| ≤ |G p c|/a C u :=
    le_div_self (abs_nonneg _) ha (r.height.trans (by norm_num))
  have hl := abs_of_pos r.joined.ends.r_pos
  have hq := (polynomial (p := p) r.abs_c (hl.le.trans (r.joined.range.2.trans
    (by norm_num : (2:ℝ) ≤ 64)))).1
  have hv : |Q p c u.r| ≤ a C u/1000000 := by
    linarith only [hq,r.size,ha,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ha.le r.height 3) ha.le]
  have ht : |u.r-c| ≤ 4096*Bottom.factor p + 50000*(|G p c|/a C u) := by
    rw [mul_div_assoc] at h₁
    linarith only [h₁,h₂,hb,abs_nonneg (G p c)]
  have hp := r.joined.sharp.trans_le h.flat
  have hj := mul_le_mul ht hv (abs_nonneg _) (by positivity)
  rw [show (4096*Bottom.factor p+50000*(|G p c|/a C u))*(a C u/1000000) =
    (4096*Bottom.factor p*a C u+50000*|G p c|)/1000000 by field_simp] at hj
  have he : |G p c| ≤ |G p u.r| + |u.r-c| * |Q p c u.r| := by
    simpa only [← abs_mul,factor p c u.r,add_sub_cancel_right] using
      abs_sub (G p u.r) ((u.r-c)*Q p c u.r)
  rw [abs_of_pos r.joined.sharp] at he
  linarith only [he,h.flat,hj,mul_le_mul_of_nonneg_left r.height hp.le,hp]

end DH5.Guide.Ready
end
