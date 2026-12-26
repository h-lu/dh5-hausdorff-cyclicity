module

public import Solution.CoreGrowth

/-! ### Variations in the scaled vertical coordinate -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core

def rate (p : Params) (c t z : ℝ) := (unit p c * V (data p c) t z)⁻¹
def domain (s : Data) := {q : Point | 0 < V s q.1 q.2}
def G (s : Data) (t z : ℝ) := (t-Vz s t z*F s t z)/V s t z
def G₂ (s : Data) (t z : ℝ) := -2*(s.C*F s t z + Vz s t z*G s t z)/V s t z
def out (p : Params) (c r t : ℝ) := Scalar.transfer (F (data p c)) r t

variable {s : Data} {p : Params} {Γ : Orbit} {c t z r : ℝ}

theorem continuousV (s : Data) : Continuous (uncurry (V s)) := by unfold uncurry V; fun_prop
theorem regular (s : Data) : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (F s)) (domain s) := by
  apply ContDiffOn.div _ _ (fun q h => (show 0 < V s q.1 q.2 from h).ne') <;>
    simp only [N,V] <;> fun_prop

theorem dxz (he : Scale p c (unit p c)) (t z : ℝ) :
    dx p c (point p c t z) = unit p c^2*V (data p c) t z ∧
    dy p c (point p c t z) = unit p c^3*N (data p c) t z := by
  have hh := project_lift he.root.2.2.2.2.ne' (unit p c*t,unit p c^2*z)
  have hx : x p c (point p c t z) = unit p c*t := congrArg Prod.fst hh
  have hy : y p c (point p c t z) = unit p c^2*z := congrArg Prod.snd hh
  rw [vx he _ hx,vy he _ hx,hy,mul_div_cancel_left₀ _ (pow_pos he.pos 2).ne']
  exact ⟨rfl,rfl⟩

theorem frame (he : Scale p c (unit p c)) :
    Scalar.Frame (normalField p) (F (data p c)) (rate p c) (point p c) (domain (data p c)) := by
  refine ⟨isOpen_lt continuous_const (continuousV _),?_,?_⟩
  · exact ((continuous_const.mul (continuousV _)).continuousOn).inv₀
      fun q hq => (mul_pos he.pos (show 0 < V (data p c) q.1 q.2 from hq)).ne'
  intro u t ht hd
  have hv : 0 < V (data p c) t (u t) := ht
  have := he.pos
  apply physical (u := fun t => unit p c*t) (v := fun t => unit p c^2*u t) he.root.2.2.2.2.ne'
  · convert (hasDerivAt_id' t).const_mul (unit p c) using 1
    rw [← point,(dxz he _ _).1,rate]
    field_simp
  convert hd.const_mul (unit p c^2) using 1
  rw [← point,(dxz he _ _).2,rate,F]
  field_simp

theorem V_d (s : Data) (t z : ℝ) : HasDerivAt (V s t) (Vz s t z) z := by
  have hd := hasDerivAt_id' z
  convert! (hd.mul ((hd.const_mul s.C).const_add (s.f+s.B*t))).const_add
    (s.p*t^2-s.b*t+s.a) using 1
  unfold Vz; ring

theorem F_d (hv : 0 < V s t z) : HasDerivAt (F s t) (G s t z) z := by
  convert! ((((hasDerivAt_id' z).const_mul t).add_const s.H).div (V_d _ _ _) hv.ne') using 1
  unfold G F N
  field_simp

theorem G_d (hv : 0 < V s t z) : HasDerivAt (G s t) (G₂ s t z) z := by
  have hd : HasDerivAt (Vz s t) (2*s.C) z := by
    simpa only [mul_one] using! (((hasDerivAt_id' z).const_mul (2*s.C)).const_add (s.f+s.B*t))
  convert! (((hd.mul (F_d hv)).const_sub t).div (V_d _ _ _) hv.ne') using 1
  simp only [G₂,G,Pi.mul_apply]
  field_simp; ring

theorem effect (hr : r < t) (ha : ∀ w ∈ Icc r t, At p c Γ w) :
    Scalar.Effect (normalField p) (point p c) r t (graph p c Γ)
      (fun w => G (data p c) w (graph p c Γ w))
      (fun w => G₂ (data p c) w (graph p c Γ w)) (out p c r t) := by
  have hu := (ha r (left_mem_Icc.mpr hr.le)).scale
  apply Scalar.effects (frame hu) (regular _) (G := G (data p c)) (H := G₂ (data p c))
  · rw [min_eq_left hr.le,max_eq_right hr.le]
    exact fun w hw => ⟨(ha w hw).speed,(ha w hw).ode⟩
  · rw [uIcc_of_le hr.le]
    exact fun w hw => mul_pos (sub_pos.mpr hr) (inv_pos.mpr (mul_pos hu.pos (ha w hw).speed))
  · rw [uIcc_of_le hr.le]
    intro w hw
    exact (((V_d _ _ _).continuousAt.tendsto).eventually_const_lt
      (ha w hw).speed).mono fun _ h => F_d h
  rw [uIcc_of_le hr.le]
  exact fun w hw => G_d (ha w hw).speed

end DH5.Line.Core
end
