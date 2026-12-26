module

public import Solution.RadialPanel

/-! ### Supporting covectors for finite disks and their limits -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

def liftedField (X : QuadField) (m v : Point) (r : ℝ) :=
  r • X.fderivCLM m v + quad X v

theorem lifted_eq {X : QuadField} {m v : Point} {r : ℝ}
    (hz : X.eval m = 0) (hr : 0 < r) :
    liftedField X m v r = r^2 • X.eval (m+r⁻¹ • v) := by
  rw [eval_add,hz,zero_add,map_smul,quad_smul,smul_add,smul_smul,smul_smul,
    show r^2*r⁻¹ = r by field_simp,show r^2*(r⁻¹)^2 = 1 by field_simp,one_smul]
  rfl

theorem lifted_cont : Continuous (fun q : QuadField × Point × Point × ℝ =>
    liftedField q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  (continuous_snd.snd.snd.smul (cont_fderiv_eval.comp
    (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)))).add
    (cont_quad.comp (continuous_fst.prodMk continuous_snd.snd.fst))

structure Profile (X : QuadField) (m : Point) (R : Point → ℝ) : Prop where
  nn : ∀ v, 0 ≤ R v
  origin : R 0 = 0
  hom : ∀ a : ℝ, 0 < a → ∀ v, R (a • v) = a*R v
  support : ∀ v, ∃ n, form n v = R v ∧ (∀ u, form n u ≤ R u) ∧
    form n (liftedField X m v (R v)) = 0

variable {X : QuadField} {m v n u : Point} {R : Point → ℝ} {C : Orbit}

theorem marked.profile (h : marked X m C) (hz : X.eval m = 0) : Profile X m (rad C m) := by
  refine ⟨rad_nonneg h.2,rad_zero _ _,fun _ ha => rad_smul h ha,fun v => ?_⟩
  by_cases hv : v = 0
  · subst v
    exact ⟨0,by simp [form],fun u => by simpa [form] using rad_nonneg h.2 u,by simp [form]⟩
  obtain ⟨n,ha,hb,hc⟩ := rad_support h hv hz
  exact ⟨n,ha,hb,by rwa [liftedField,form_add,form_smul]⟩

namespace Profile

def size (R : Point → ℝ) := R (1,0)+R (-1,0)+R (0,1)+R (0,-1)

variable (h : Profile X m R)
include h

theorem bound (hn : ∀ z, form n z ≤ R z) : |n.1| ≤ size R ∧ |n.2| ≤ size R := by
  have a := hn (1,0)
  have b := hn (-1,0)
  have c := hn (0,1)
  have d := hn (0,-1)
  simp [form] at a b c d
  unfold size
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [a,b,c,d,h.nn (1,0),h.nn (-1,0),h.nn (0,1),h.nn (0,-1)]

theorem size_nn : 0 ≤ size R :=
  add_nonneg (add_nonneg (add_nonneg (h.nn _) (h.nn _)) (h.nn _)) (h.nn _)

theorem diff (u v : Point) : R u-R v ≤ 2*size R*dist u v := by
  obtain ⟨n,ha,hb,_⟩ := h.support u
  obtain ⟨hi,hj⟩ := h.bound hb
  rw [← ha]
  apply (sub_le_sub_left (hb v) _).trans
  rw [← form_sub,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul,
    add_mul (size R)]
  exact (le_abs_self _).trans ((abs_add_le _ _).trans (by
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hi (le_max_left _ _) (abs_nonneg _) h.size_nn)
      (mul_le_mul hj (le_max_right _ _) (abs_nonneg _) h.size_nn)))

theorem lip : LipschitzWith (Real.toNNReal (2*size R)) R := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [Real.toNNReal_of_nonneg (by have := h.size_nn; positivity),Real.dist_eq,abs_le,neg_le]
  exact ⟨by rw [neg_sub,dist_comm]; exact h.diff v u,h.diff u v⟩

theorem cont : Continuous R := h.lip.continuous
end Profile

end DH5
end
