module

public import Solution.RegularForced
public import Solution.Projection

/-! ### Calculus for uniform exponential bounds on one flight -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

def Ew (k t : ℝ) := Real.exp (k*t)
def Env (t x A k : ℝ) := |x| ≤ A*Ew k t

theorem Ew_pos (k t : ℝ) : 0 < Ew k t := Real.exp_pos _
theorem Ew_d (k t : ℝ) : HasDerivAt (Ew k) (k*Ew k t) t := by
  convert! ((hasDerivAt_id' t).const_mul k).exp using 1
  simp [Ew,mul_comm]

@[simp] theorem Ew_zero (k : ℝ) : Ew k 0 = 1 := by simp [Ew]
@[simp] theorem zero_Ew (t : ℝ) : Ew 0 t = 1 := by simp [Ew]
theorem Ew_add (k j t : ℝ) : Ew (k+j) t = Ew k t*Ew j t := by
  rw [Ew,add_mul,Real.exp_add]; rfl

variable {t x y A B k j T : ℝ}
namespace Env
theorem const (h : |x| ≤ A) (t : ℝ) : Env t x A 0 := by simpa [Env]
theorem pos (h : Env t x A k) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (Ew_pos _ _)
theorem raise (h : Env t x A k) (ha : A ≤ B) : Env t x B k :=
  le_trans h (mul_le_mul_of_nonneg_right ha (Ew_pos _ _).le)
theorem rate (h : Env t x A k) (ht : 0 ≤ t) (hk : k ≤ j) : Env t x A j :=
  le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hk ht)) h.pos)
theorem weaken (h : Env t x A k) (ht : 0 ≤ t) (ha : A ≤ B) (hk : k ≤ j) :
    Env t x B j := (h.raise ha).rate ht hk
theorem bound (h : Env t x A k) (ht : 0 ≤ t) (hk : k ≤ 0) : |x| ≤ A := by
  simpa [Env] using h.rate ht hk
theorem mul (h : Env t x A k) (g : Env t y B j) : Env t (x*y) (A*B) (k+j) := by
  rw [Env,abs_mul,Ew_add,mul_mul_mul_comm]
  exact mul_le_mul h g (abs_nonneg _) (mul_nonneg h.pos (Ew_pos _ _).le)
theorem cmul (h : Env t x A k) (hy : |y| ≤ B) : Env t (y*x) (B*A) k := by
  simpa only [zero_add] using (const hy t).mul h
theorem scale (h : Env t x A k) (hy : 0 ≤ y) : Env t (y*x) (y*A) k :=
  h.cmul (abs_of_nonneg hy).le
theorem mulc (h : Env t x A k) (hy : |y| ≤ B) : Env t (x*y) (A*B) k := by
  simpa only [add_zero] using h.mul (const hy t)
theorem neg (h : Env t x A k) : Env t (-x) A k := by rw [Env,abs_neg]; exact h
theorem add (h : Env t x A k) (g : Env t y B k) : Env t (x+y) (A+B) k := by
  rw [Env,add_mul]; exact (abs_add_le _ _).trans (add_le_add h g)
theorem sub (h : Env t x A k) (g : Env t y B k) : Env t (x-y) (A+B) k := by
  rw [Env,add_mul]; exact (abs_sub _ _).trans (add_le_add h g)
theorem at_zero (h : Env 0 x A k) : |x| ≤ A := by simpa [Env] using h
theorem le (h : Env t x A k) : x ≤ A*Ew k t := (le_abs_self _).trans h
theorem lo (h : Env t x A k) : -x ≤ A*Ew k t := (neg_le_abs _).trans h
theorem tail (h : Env T x A k) (hk : k ≤ 0) (ht : t ≤ T) : Env t x A k :=
  le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht hk)) h.pos)

end Env

theorem area {f : ℝ → ℝ} (ht : t ∈ Icc 0 T) (hk : 0 < k) (ha : 0 ≤ A)
    (hf : ∀ s ∈ Icc t T, ∃ d, HasDerivAt f d s ∧ Env s d A (-k)) :
    Env t (f T-f t) (A/k) (-k) := by
  have h (r : ℝ) (hr : |r| ≤ 1) : r*(f T-f t) ≤ A/k*Ew (-k) t := by
    have h₀ : r*f T+A/k*Ew (-k) T ≤ r*f t+A/k*Ew (-k) t := by
      apply Core.dec (f := fun s => r*f s+A/k*Ew (-k) s) ht.2
      intro s hs
      obtain ⟨d,hd,hh⟩ := hf s hs
      refine ⟨_,(hd.const_mul r).add ((Ew_d (-k) s).const_mul (A/k)),?_⟩
      have he : r*d ≤ A*Ew (-k) s := by
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hh
      rw [← mul_assoc, mul_neg,div_mul_cancel₀ _ hk.ne']
      linarith only [he]
    linarith only [h₀,mul_nonneg (div_nonneg ha hk.le) (Ew_pos (-k) T).le]
  rw [Env,abs_le]
  constructor <;> linarith only [h 1 (by norm_num),h (-1) (by norm_num)]

end DH5.Line.Lane
end
