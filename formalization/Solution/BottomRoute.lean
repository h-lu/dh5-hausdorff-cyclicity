module

public import Solution.SlopeJet

/-! ### Reconstructing positive physical travel on the lower chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Bottom

def clock (p : Params) (t w : ℝ) := (speed p t w)⁻¹

theorem frame (p : Params) : Scalar.Frame (normalField p) (F p) (clock p) point (valid p) := by
  refine ⟨valid_open _,?_,?_⟩
  · change ContinuousOn (fun q : Point => (speed p q.1 q.2)⁻¹) (valid p)
    apply ContinuousOn.inv₀ (f := fun q : Point => speed p q.1 q.2) _ (fun _ (h : _ ∈ valid p) => h.2.ne')
    unfold speed g
    apply ContinuousOn.sub (by fun_prop)
    exact ContinuousOn.div (by fun_prop) continuousOn_snd (fun _ (h : _ ∈ valid p) => h.1.ne')
  intro w t ht hd
  have hw : 0 < w t := ht.1
  have hs : 0 < speed p t (w t) := ht.2
  rw [eval _ _ hw.ne']
  convert (hd.inv hw.ne').smul ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (-1:ℝ))) using 1
  · rfl
  ext <;> dsimp [clock,F] <;> field_simp <;> ring

variable {p : Params} {C : Orbit} {x : ℝ}

theorem route (hp : Gate p) (hx : x ∈ inputs) :
    Route (normalField p) (point (-a)) (point a) x (T p) := by
  obtain ⟨φ,hφ⟩ := crossing hp hx
  have hr := (frame p).route hφ.toPassage
    (fun t ht => ⟨(hφ.box t ht).pos,hφ.fast hp ht⟩)
    (fun t ht => mul_pos (by norm_num [a]) (inv_pos.mpr (hφ.fast hp ht)))
  exact hr.reparam (g := id) contDiffAt_id rfl
    (hr.1.congr_of_eventuallyEq hφ.germ) (Eventually.of_forall fun _ => rfl)
    (hφ.germ.mono fun _ he => congrArg _ he)

def cross (p : Params) (u : ℝ) := 64*T p (-u/64)

theorem start_point (u : ℝ) : Chart.point 64 u = point (-a) (-u/64) := by
  ext <;> dsimp [point,Chart.point,a] <;> ring

theorem end_point (u : ℝ) : Chart.point (-64) (64*u) = point a u := by
  ext <;> dsimp [point,Chart.point,a] <;> ring

theorem enter (h : marked (normalField p) 0 C) :
    -Chart.left C 64/64 = W C (-a) := by
  rw [V_eq h (neg_neg_of_pos a_pos)]
  norm_num [a,Chart.left]; ring

theorem depart (h : marked (normalField p) 0 C) :
    cross p (Chart.left C 64) = Chart.U C (-64) := by
  rw [cross,enter h,marked_T h,U_eq h a_pos]
  norm_num [a]; ring

theorem cross_route (hp : Gate p) (hx : -x/64 ∈ inputs) :
    Route (normalField p) (Chart.point 64) (Chart.point (-64)) x (cross p) := by
  have hr := route hp hx
  have hc : C2 (fun s : ℝ => -s/64) x := by unfold C2; fun_prop
  have hh : C2 (cross p) x := contDiffAt_const.mul (hr.1.comp x (f := fun s => -s/64) hc)
  exact hr.reparam hc rfl hh (Eventually.of_forall start_point) (Eventually.of_forall
    fun s => end_point _)

end DH5.Bottom
end
