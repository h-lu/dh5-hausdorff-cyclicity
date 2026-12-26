module

public import Solution.WindowFive
public import Solution.NormalizedOrbit

/-! ### Lifting the exact physical coefficients and the inverse frame -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

def phys (X : ℕ → QuadField) (m : ℕ → Point) : Phys :=
  ⟨seq fun i => ((X i).fderivCLM (m i) (1,0)).1, seq fun i => ((X i).fderivCLM (m i) (0,1)).1,
   seq fun i => ((X i).fderivCLM (m i) (1,0)).2, seq fun i => ((X i).fderivCLM (m i) (0,1)).2,
   seq fun i => (X i).p20,seq fun i => (X i).p11,seq fun i => (X i).p02,
   seq fun i => (X i).q20,seq fun i => (X i).q11,seq fun i => (X i).q02⟩

def axes (B : ℕ → Basis2) : Axes :=
  ⟨seq fun i => ((B i).symm (1,0)).1,seq fun i => ((B i).symm (0,1)).1,
   seq fun i => ((B i).symm (1,0)).2,seq fun i => ((B i).symm (0,1)).2⟩

def model (p : ℕ → Params) : Model := ⟨seq fun i => (p i).ε^2,seq fun i => (p i).a₀,
  seq fun i => (p i).a₁,seq fun i => (p i).a₂,seq fun i => (p i).δ⟩

def rate (X : ℕ → QuadField) (m : ℕ → Point) := seq fun i => tr (X i) (m i)/2

variable {X : ℕ → QuadField} {m : ℕ → Point} {C : ℕ → Orbit} {p : ℕ → Params}
    {B : ℕ → Basis2} {β : ℕ → ℝ} {q : ℝ}

theorem phys_lim (hx : Tendsto X atTop (𝓝 base)) (hm : Tendsto m atTop (𝓝 m₀)) :
    (phys X m).Close := by
  have ht (v : Point) : Tendsto (fun i => (X i).fderivCLM (m i) v) atTop (𝓝 v) := by
    have he := (cont_fderiv_eval.tendsto _).comp
      (hx.prodMk_nhds (hm.prodMk_nhds (tendsto_const_nhds (x := v))))
    simpa [Function.comp_def] using he
  have hh (k : Fin 12) := seq_lim (((continuous_coef k).tendsto _).comp hx)
  exact ⟨seq_lim (ht (1,0)).fst_nhds,seq_lim (ht (0,1)).fst_nhds,seq_lim (ht (1,0)).snd_nhds,
    seq_lim (ht (0,1)).snd_nhds,hh 3,hh 4,hh 5,hh 9,hh 10,hh 11⟩

theorem rate_lim (hx : Tendsto X atTop (𝓝 base)) (hm : Tendsto m atTop (𝓝 m₀)) :
    Lim (rate X m) 1 := by
  apply seq_lim
  simpa using! (((tr_cont.tendsto _).comp (hx.prodMk_nhds hm)).div_const 2)

theorem phys_rot : phys (fun i => rotate (X i) (β i)) m =
    (phys X m).rot (seq fun i => Real.cos (β i)) (seq fun i => Real.sin (β i)) := by
  dsimp [phys,Phys.rot]
  simp_rw [rotate_deriv]
  rfl

theorem axes_ne (B : ℕ → Basis2) : (axes B).det ≠ 0 := by
  rw [Axes.det,mul_comm (axes B).j]
  exact seq_ne (f := fun i => det2 ((B i).symm (1,0)) ((B i).symm (0,1)))
    (Eventually.of_forall fun i => by
      have h := det2_linearEquiv_ne_zero (B i).symm
      simpa using! h)

theorem repr (A : Point ≃ₗ[ℝ] Point) (z : Point) :
    A z = ((A (1,0)).1*z.1+(A (0,1)).1*z.2,(A (1,0)).2*z.1+(A (0,1)).2*z.2) := by
  have he : z = z.1 • ((1:ℝ),0) + z.2 • ((0:ℝ),1) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  ext <;> dsimp <;> ring

theorem lin_repr (A : Point →L[ℝ] Point) (z : Point) :
    A z = ((A (1,0)).1*z.1+(A (0,1)).1*z.2,(A (1,0)).2*z.1+(A (0,1)).2*z.2) := by
  have he : z = z.1 • ((1:ℝ),0) + z.2 • ((0:ℝ),1) := by ext <;> simp
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  ext <;> dsimp <;> ring

end DH5.Window
end
