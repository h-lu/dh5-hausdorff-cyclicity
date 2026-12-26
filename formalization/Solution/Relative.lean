module

public import Solution.Limits

/-! ### Products and quotients with vanishing normalized error -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

variable {ι : Type*} {l : Filter ι} {D f g a : ι → ℝ}

def Relative (l : Filter ι) (D f : ι → ℝ) : Prop :=
  Tendsto (fun i => (f i-1)/D i) l (𝓝 0)

def Distances (l : Filter ι) (D : ι → ℝ) : Prop :=
  ∀ᶠ i in l, 0 < D i ∧ D i ≤ 4

namespace Relative

theorem estimate (hd : Distances l D) (ha : Tendsto a l (𝓝 0))
    (he : ∀ᶠ i in l, |f i-1| ≤ a i*D i) : Relative l D f := by
  apply abs_bound_zero ha
  filter_upwards [hd,he] with i hi h
  rwa [abs_div,abs_of_pos hi.1,div_le_iff₀ hi.1]

theorem small (hd : Distances l D) (ha : Tendsto a l (𝓝 0))
    (he : ∀ᶠ i in l, |f i| ≤ a i*D i) : Tendsto f l (𝓝 0) := by
  have ht := ha.mul_const 4
  rw [zero_mul] at ht
  apply abs_bound_zero ht
  filter_upwards [hd,he] with i hi h
  exact h.trans (mul_le_mul_of_nonneg_left hi.2
    (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hi.1))

theorem logarithm (hd : Distances l D) (ha : Tendsto a l (𝓝 0))
    (hp : ∀ᶠ i in l, 0 < f i)
    (he : ∀ᶠ i in l, |Real.log (f i)| ≤ a i*D i) : Relative l D f := by
  have ht := small (f := fun i => Real.log (f i)) hd ha he
  have hm := ha.const_mul 2
  rw [mul_zero] at hm
  apply estimate hd hm
  filter_upwards [hp,he,ht.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1)] with i hi hh hk
  have hn := Real.abs_exp_sub_one_le hk.le
  rw [Real.exp_log hi] at hn
  linarith only [hn,hh]

theorem lim (h : Relative l D f) (hd : Distances l D) : Tendsto f l (𝓝 1) := by
  have hh := (show Tendsto (fun i => (f i-1)/D i) l (𝓝 0) from h).abs
  rw [abs_zero] at hh
  have hm : Tendsto (fun i => f i-1) l (𝓝 0) := by
    apply small hd hh
    filter_upwards [hd] with i hi
    rw [abs_div,abs_of_pos hi.1,div_mul_cancel₀ _ hi.1.ne']
  simpa using hm.add_const 1

theorem mul (h : Relative l D f) (k : Relative l D g) (hd : Distances l D) :
    Relative l D (fun i => f i*g i) := by
  have he := k.lim hd
  unfold Relative at *
  have hh := (h.mul he).add k
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards with i
  ring

theorem div (h : Relative l D f) (k : Relative l D g) (hd : Distances l D) :
    Relative l D (fun i => f i/g i) := by
  have he := k.lim hd
  unfold Relative at *
  have hh := (h.sub k).div he one_ne_zero
  rw [sub_self,zero_div] at hh
  apply hh.congr'
  filter_upwards [he.eventually_const_lt zero_lt_one] with i hi
  simp only [Pi.div_apply]
  rw [← sub_div,sub_sub_sub_cancel_right,div_right_comm,sub_div,div_self hi.ne']

end Relative

end DH5
end
