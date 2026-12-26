module

public import Solution.LowExit

/-! ### Explicit limiting solutions at both ends of the finite passage -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

def model (w x t : ℝ) := 1-t+intercept w x * Real.exp (-t)

theorem model_eq (w x t : ℝ) : model w x t = 1-t+(w+x-1)*Real.exp (x-t) := by
  rw [model,intercept,mul_assoc,← Real.exp_add,sub_eq_add_neg x]

theorem model_start (w x : ℝ) : model w x x = w := by rw [model_eq]; simp

theorem model_d (w x t : ℝ) : HasDerivAt (model w x) (-(model w x t+t)) t := by
  convert! ((hasDerivAt_id' t).const_sub 1).add
    ((hasDerivAt_id' t).neg.exp.const_mul (intercept w x)) using 1
  dsimp [model]; ring

namespace Law
variable {L : Law} {J : Cuts} {q : Param} {x y j s c d : ℝ}

def reference (J : Cuts) := 1-Real.exp J.Z

def baseLeg (J : Cuts) (j x : ℝ) := (j/J.N)*model (signed j J.Z) x (-j*J.N)

theorem base_d (J : Cuts) (j x : ℝ) : HasDerivAt (baseLeg J j)
    (j/J.N*((signed j J.Z+x)*Real.exp x*Real.exp (j*J.N))) x := by
  have hh := intercept_d (hasDerivAt_const x (signed j J.Z)) (hasDerivAt_id' x)
  convert! (((hh.mul_const (Real.exp (-(-j*J.N)))).const_add (1- -j*J.N)).const_mul
    (j/J.N)) using 1
  simp

theorem reg_zero {u t : ℝ} (hq : q.2.1 = 0) (hu : u ≠ 0) :
    L.regular.rhs q t u = -(u+t) := by
  change -(u*L.U q 1 t u)/L.cross q 1 t u = _
  simp only [cross,U,hq,zero_mul,add_zero,one_mul,one_pow]
  field_simp

theorem model_leg (hq : q.2.1 = 0) (hx : 0 < j*(x+j*J.N))
    (h : ∀ t ∈ uIcc x (-j*J.N), model (signed j J.Z) x t ≠ 0) : L.GoodLeg J q j x := by
  refine ⟨hx,model (signed j J.Z) x,model_start ..,fun t ht => ?_⟩
  have hn := h t ht
  constructor
  · change 0 < _ * L.cross _ _ _ _
    simp only [cross,hq,zero_mul,add_zero,one_pow,one_mul]
    exact mul_self_pos.mpr hn
  rw [reg_zero hq hn]
  exact model_d ..

theorem model_right (L : Law) (hZ : Real.exp J.Z ≤ 1/8) (hN : 1 < J.N) :
    L.GoodLeg J center 1 (reference J) := by
  have hp : 0 < reference J := by unfold reference; linarith
  apply model_leg rfl (by linarith)
  intro t ht
  rw [neg_one_mul,uIcc_of_ge (by linarith : -J.N ≤ reference J)] at ht
  rw [model_eq]
  have hs : t < 1 := ht.2.trans_lt (sub_lt_self _ (Real.exp_pos _))
  rw [show signed 1 J.Z+reference J-1=0 by unfold signed reference; ring,zero_mul,add_zero]
  exact (sub_pos.mpr hs).ne'

theorem model_left (L : Law) (hZ : Real.exp J.Z ≤ 1/8) (hN : 1 < J.N)
    (hx : x ∈ Icc (1/4:ℝ) (3/4)) : L.GoodLeg J center (-1) x := by
  apply model_leg rfl (by linarith only [hN,hx.2])
  intro t ht
  rw [neg_neg,one_mul,uIcc_of_le (by linarith only [hx.2,hN] : x ≤ J.N)] at ht
  have hh : signed (-1) J.Z+x-1 < 0 := by
    unfold signed; linarith only [hx.2,Real.exp_pos J.Z]
  have hu : model (signed (-1) J.Z) x t ≤ model (signed (-1) J.Z) x x := by
    apply Line.Core.dec ht.1
    intro s hs
    refine ⟨_,model_d ..,?_⟩
    rw [model_eq]
    have he := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hs.1)
    have h' := mul_le_mul_of_nonpos_left he hh.le
    unfold signed at *
    linarith only [hZ,h',hx.1]
  rw [model_start] at hu
  rw [signed,neg_one_mul] at hu ⊢
  exact (hu.trans_lt (neg_neg_of_pos (Real.exp_pos _))).ne

end Law

end DH5.Three
end
