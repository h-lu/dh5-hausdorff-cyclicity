module

public import Solution.ChartBounds
public import Solution.Limits

/-! ### Limiting coefficients, selected directions and support bounds -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

def gp (p : Params) (s : ℝ) := p.a₁ + 2*p.a₂*s + 3*p.δ*s^2

theorem deriv_G (p : Params) (s : ℝ) : deriv (G p) s = gp p s := by
  have h := hasDerivAt_id' s
  have hd := (((h.const_mul p.a₁).const_add p.a₀).add ((h.pow 2).const_mul p.a₂)).add
    ((h.pow 3).const_mul p.δ)
  refine hd.deriv.trans ?_
  unfold gp
  ring

variable {ι κ : Type*} {l : Filter ι} {p : ι → Params} {C : ι → Orbit} {q a : ℝ}

structure Coeff (l : Filter ι) (p : ι → Params) (q a : ℝ) : Prop where
  pos : ∀ᶠ i in l, 0 < (p i).ε
  eps : Tendsto (fun i => (p i).ε) l (𝓝 0)
  a₀ : Tendsto (fun i => (p i).a₀) l (𝓝 a)
  a₁ : Tendsto (fun i => (p i).a₁) l (𝓝 q)
  a₂ : Tendsto (fun i => (p i).a₂) l (𝓝 0)
  δ : Tendsto (fun i => (p i).δ) l (𝓝 0)
  scale : ∃ b, Tendsto (fun i => (p i).δ/(p i).ε^2) l (𝓝 b)

namespace Coeff
variable (h : Coeff l p q a) {s u : ι → ℝ} {t r : ℝ}
include h

theorem comp {g : Filter κ} {j : κ → ι} (hj : Tendsto j g l) :
    Coeff g (p ∘ j) q a :=
  ⟨hj.eventually h.pos, h.eps.comp hj,h.a₀.comp hj,h.a₁.comp hj,h.a₂.comp hj,h.δ.comp hj,
    ⟨_,h.scale.choose_spec.comp hj⟩⟩

theorem lim_M (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => M (p i) (s i)) l (𝓝 1) := by
  simpa [M] using! (((h.eps.pow 2).mul (hs.pow 2)).const_add 1)

theorem lim_m (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => m₁ (p i) (s i)) l (𝓝 1) := by
  simpa [m₁] using! (tendsto_const_nhds (x := (1:ℝ))).sub ((h.eps.pow 2).mul hs)

theorem lim_P (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => P (p i) (s i)) l (𝓝 t) := by
  simpa [P] using! hs.sub (h.δ.mul (hs.pow 2))

theorem lim_G (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => G (p i) (s i)) l (𝓝 (a+q*t)) := by
  simpa [G] using! ((h.a₀.add (h.a₁.mul hs)).add (h.a₂.mul (hs.pow 2))).add (h.δ.mul (hs.pow 3))

theorem lim_gp (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => gp (p i) (s i)) l (𝓝 q) := by
  simpa [gp] using! (h.a₁.add ((h.a₂.const_mul 2).mul hs)).add
    ((h.δ.const_mul 3).mul (hs.pow 2))

theorem lim_H (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => H (p i) (s i)) l (𝓝 (t-(a+q*t))) := by
  simpa [H,m₁] using! ((h.lim_M hs).mul (h.lim_P hs)).sub ((h.lim_m hs).mul (h.lim_G hs))

theorem lim_den (hs : Tendsto s l (𝓝 t)) (hu : Tendsto u l (𝓝 r)) :
    Tendsto (fun i => den (p i) (s i) (u i)) l (𝓝 (r+(a+q*t))) := by
  simpa [den] using! ((h.lim_M hs).mul hu).add (h.lim_G hs)

theorem lim_num (hs : Tendsto s l (𝓝 t)) (hu : Tendsto u l (𝓝 r)) :
    Tendsto (fun i => num (p i) (s i) (u i)) l (𝓝 (r+t)) := by
  simpa [num] using! ((h.lim_m hs).mul hu).add (h.lim_P hs)

theorem lim_curv (hs : Tendsto s l (𝓝 t)) (hu : Tendsto u l (𝓝 r))
    (he : (1-q)*t = a) :
    Tendsto (fun i => curv (p i) (s i) (u i)) l (𝓝 (1-q-(r+(a+q*t)))) := by
  have h₁ := hs.const_add 1
  have hm := h.lim_m hs
  have hb := ((hu.add hs).mul hm).add (((((h.eps.pow 2).neg.mul hu).add_const 1).sub
    ((h.δ.const_mul 2).mul hs)).mul h₁)
  have hc := (((hu.add (h.a₀.const_mul 2)).add (h.a₁.mul hs)).mul hm).add
    (((hu.add h.a₁).add (((h.a₂.const_add 1).const_mul 2).mul hs)).mul h₁)
  convert (h₁.mul hb).sub (hm.mul hc) using 2
  congr 1
  linear_combination -he

end Coeff

structure Family (l : Filter ι) (p : ι → Params) (C : ι → Orbit) (q a : ℝ)
    (c d : ι → ℝ) (x y : ℝ) : Prop extends Coeff l p q a where
  slack : Tendsto (fun i => Chart.slack (C i)) l (𝓝 0)
  reg : ∀ᶠ i in l, Regular (p i) (C i)
  cg : ∀ᶠ i in l, G (p i) (c i) = 0
  dh : ∀ᶠ i in l, H (p i) (d i) = 0
  lim_c : Tendsto c l (𝓝 x)
  lim_d : Tendsto d l (𝓝 y)
  c_range : x ∈ Icc (0:ℝ) 1
  d_range : y ∈ Icc (-1:ℝ) 0
  c_eq : a+q*x = 0
  d_eq : (1-q)*y = a

variable {c d : ι → ℝ} {x y : ℝ}

theorem Family.comp (h : Family l p C q a c d x y) {g : Filter κ} {j : κ → ι}
    (hj : Tendsto j g l) :
    Family g (p ∘ j) (C ∘ j) q a (c ∘ j) (d ∘ j) x y :=
  ⟨h.toCoeff.comp hj,h.slack.comp hj,hj.eventually h.reg,hj.eventually h.cg,hj.eventually h.dh,
    h.lim_c.comp hj,h.lim_d.comp hj,h.c_range,h.d_range,h.c_eq,h.d_eq⟩

end DH5.Chart
end
