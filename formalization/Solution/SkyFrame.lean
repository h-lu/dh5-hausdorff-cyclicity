module

public import Solution.Sky

/-! ### Realization of the upper passage in the physical plane -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line

def back (p : Params) (c : ℝ) (v : Point) : Point :=
  let z := M p c*v.2/D p c
  let u := (v.1-E p c*z)/D p c
  (u,c*u+z)

variable {p : Params} {c : ℝ}
theorem back_linear (hd : D p c ≠ 0) (v : Point) : back p c (linear p c v) = v := by
  have hm := Chart.M_pos p c
  have hh : M p c*(linear p c v).2/D p c = Z c v := by dsimp [linear]; field_simp
  have hx : ((linear p c v).1-E p c*Z c v)/D p c = v.1 := by dsimp [linear]; field_simp; ring
  dsimp only [back]
  rw [hh,hx]; simp [Z]

theorem lift_deriv {u v : ℝ → ℝ} {s a b : ℝ} (hu : HasDerivAt u a s)
    (hv : HasDerivAt v b s) (p : Params) (c : ℝ) :
    HasDerivAt (fun t => lift p c (u t,v t)) (back p c (a,b)) s := by
  have hz := ((hv.sub_const 1).const_mul (M p c)).div_const (D p c)
  have hx := ((hu.add_const (h p c)).sub (hz.const_mul (E p c))).div_const (D p c)
  exact hx.prodMk ((hx.const_mul c).add hz)

theorem physical {u v : ℝ → ℝ} {s τ : ℝ} (hd : D p c ≠ 0)
    (hu : HasDerivAt u (τ*dx p c (lift p c (u s,v s))) s)
    (hv : HasDerivAt v (τ*dy p c (lift p c (u s,v s))) s) :
    HasDerivAt (fun t => lift p c (u t,v t)) (τ • (normalField p).eval (lift p c (u s,v s))) s := by
  convert lift_deriv hu hv p c using 1
  let w := (normalField p).eval (lift p c (u s,v s))
  change τ • w = back p c (τ*(linear p c w).1,τ*(linear p c w).2)
  rw [← back_linear hd (τ • w)]
  congr 1
  ext <;> dsimp [linear,Z] <;> ring

namespace Sky

def direction (p : Params) (c s : ℝ) := back p c (-s,1)

theorem direction_ne (hd : D p c ≠ 0) (s : ℝ) : direction p c s ≠ 0 := by
  intro he
  have hz : Z c (direction p c s) = M p c/D p c := by dsimp [Z,direction,back]; ring
  have hm := (div_ne_zero (Chart.M_pos p c).ne' hd)
  rw [he] at hz
  exact hm (by simpa [Z] using hz.symm)

theorem point_eq (p : Params) (c s r : ℝ) :
    point p c s r = Real.exp r • direction p c s := by
  ext <;> dsimp [point,lift,direction,back] <;> ring

variable (g : GSimple p c)
include g

theorem regular : ContDiff ℝ (⊤ : ℕ∞) (uncurry (F p c)) := by
  apply ContDiff.div _ _ (fun _ => (speed g _ _).ne') <;>
    simp only [num,den,quad,lin] <;> fun_prop

theorem frame : Scalar.Frame (normalField p) (F p c) (rate p c) (point p c) univ := by
  refine ⟨isOpen_univ,?_,?_⟩
  · exact (Continuous.inv₀ (f := uncurry (den p c))
      (by unfold uncurry den lin quad; fun_prop) (fun _ => (speed g _ _).ne')).continuousOn
  intro u t _ hd
  obtain ⟨hx,hy⟩ := velocity g t (u t)
  have hu := speed g t (u t)
  apply physical (u := fun s => -s*Real.exp (u s)-h p c)
    (v := fun s => 1+Real.exp (u s)) g.2.2.2.2.ne'
  · convert (((hasDerivAt_id' t).neg.mul hd.exp).sub_const (h p c)) using 1
    rw [← point,hx,rate,F]
    simp only [Pi.neg_apply]
    field_simp; ring
  convert hd.exp.const_add 1 using 1
  rw [← point,hy,rate,F]
  field_simp

end Sky

end DH5.Line
end
