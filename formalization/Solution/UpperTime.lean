module

public import Solution.Upper
public import Solution.InvertArc

/-! ### The upper passage parametrized by logarithmic height -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Upper

open Scalar

def height (a z : ℝ) := a*Real.exp (-z)
def A (p : Params) (a z s : ℝ) := D p s (height a z)/f p s (height a z)
def B (p : Params) (s : ℝ) := D p s 0/f p s 0
def σ (p : Params) (a z s : ℝ) := height a z/f p s (height a z)
def Z (a z s : ℝ) := point s (height a z)
def domain (p : Params) (a : ℝ) := {u : Point | 0 < f p u.2 (height a u.1)}
def start (a s : ℝ) := point s a
def finish (z : ℝ) := Chart.point (-1) (-Real.exp z)

variable {p : Params} {C : Orbit} {a b : ℝ}

theorem height_pos (ha : 0 < a) (z : ℝ) : 0 < height a z := mul_pos ha (Real.exp_pos _)

theorem regular (p : Params) (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (A p a)) (domain p a) := by
  apply ContDiffOn.div _ _ (fun x hx => (show 0 < f p x.2 (height a x.1) from hx).ne') <;>
    simp only [D,f,Bottom.g,height] <;> fun_prop

theorem frame (p : Params) (ha : 0 < a) :
    Frame (normalField p) (A p a) (σ p a) (Z a) (domain p a) := by
  constructor
  · unfold domain f height
    exact isOpen_lt continuous_const (by fun_prop)
  · apply ContinuousOn.div _ _ (fun x hx => (show 0 < f p x.2 (height a x.1) from hx).ne') <;>
      simp only [f,height] <;> fun_prop
  intro u t ht hu
  have hw := height_pos ha t
  have hf : 0 < f p (u t) (height a t) := ht
  have hd : HasDerivAt (height a) (-height a t) t := by
    simpa [height] using! (hasDerivAt_id' t).neg.exp.const_mul a
  have hh : HasDerivAt (fun s => (-u s,(1:ℝ))) (-A p a t (u t),0) t :=
    hu.neg.prodMk (hasDerivAt_const _ _)
  unfold Z
  rw [eval p _ hw.ne']
  convert (hd.inv hw.ne').smul hh using 1
  · rfl
  ext <;> dsimp [σ,A] <;> field_simp <;> ring

theorem physical (ha : 0 < a) (t : ℝ) :
    Z a t 1 = finish (Real.log a-t) := by
  ext <;> dsimp [Z,point,height,finish,Chart.point] <;>
    rw [sub_eq_add_neg,Real.exp_add,Real.exp_log ha] <;> simp

def time (C : Orbit) (a s : ℝ) := Real.log a - Real.log (W C s)

theorem recover (hc : inside C 0) (ha : 0 < a) (s : ℝ) :
    height a (time C a s) = W C s := by
  rw [height,time,neg_sub,Real.exp_sub,Real.exp_log (pos hc s),Real.exp_log ha]
  field_simp

structure Arc (p : Params) (C : Orbit) (b : ℝ) (x : ℝ → ℝ) : Prop where
  duration : 0 < time C (W C b) 1
  initial : x 0 = b
  terminal : x (time C (W C b) 1) = 1
  coord : ∀ t ∈ Icc 0 (time C (W C b) 1),
    x t ∈ Icc b 1 ∧ (t,x t) ∈ domain p (W C b) ∧
    0 < A p (W C b) t (x t) ∧ HasDerivAt x (A p (W C b) t (x t)) t

theorem arc (h : marked (normalField p) 0 C) (hb : b < 1)
    (hf : ∀ s ∈ Icc b 1, 0 < f p s (W C s)) : ∃ x, Arc p C b x := by
  have hd (s) (hs : s ∈ Icc b 1) : ∀ᶠ z in 𝓝 s,
      HasDerivAt (time C (W C b)) (f p z (W C z)/D p z (W C z)) z ∧
      0 < f p z (W C z)/D p z (W C z) := by
    have hc : Continuous (fun z => f p z (W C z)) := by
      have hw := (envelope h).continuous
      unfold f; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hf s hs))] with z hz
    have hw := pos h.2 z
    refine ⟨?_,div_pos hz (speed h _)⟩
    convert ((ode h z).log hw.ne').const_sub (Real.log (W C b)) using 1
    · rfl
    rw [F]; field_simp
  obtain ⟨hp,x,h₀,h₁,hx⟩ := invert_arc (F := fun z => f p z (W C z)/D p z (W C z)) hb hd
  rw [show time C (W C b) b = 0 by simp [time]] at hp h₀ hx
  refine ⟨x,hp,h₀,h₁,?_⟩
  intro t ht
  obtain ⟨hs,he,hd'⟩ := hx t ht
  have hw := recover h.2 (pos h.2 b) (x t)
  rw [he] at hw
  refine ⟨hs,?_,?_,?_⟩
  · change 0 < f p _ (height _ _)
    rw [hw]; exact hf _ hs
  · rw [A,hw]; exact div_pos (speed h _) (hf _ hs)
  rw [A,hw,← inv_div]
  exact hd'

end DH5.Upper
end
