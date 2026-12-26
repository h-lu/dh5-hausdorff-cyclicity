module

public import Solution.Envelope

/-! ### The two scalar equations and monotonicity of the slopes -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Chart

def F (p : Params) (s u : ℝ) := -(u*num p s u) / den p s u

def Rhs (p : Params) (s v : ℝ) := -F p s (-v)

variable {p : Params} {C : Orbit} {s u : ℝ}

theorem Hit.ne_den (hu : Hit C s u) (h : marked (normalField p) 0 C) :
    den p s u ≠ 0 := left_ne_zero_of_mul (hu.sign h).ne'

theorem Hit.snd (hu : Hit C s u) (h : marked (normalField p) 0 C) {n : Point}
    (hn : Support (normalField p) C 0 (point s u) n) :
    F p s u = n.2 := by
  rw [F,div_eq_iff (hu.ne_den h)]
  linarith only [hu.ode hn]

theorem F_eq (p : Params) (s u : ℝ) (hd : den p s u ≠ 0) :
    F p s u = -m₁ p s/M p s*u - (u*H p s)/(M p s*den p s u) := by
  have hm := M_pos p s
  rw [F,H_eq p s u]
  field_simp; ring

theorem rhs_eq (p : Params) (s v : ℝ) :
    Rhs p s v = v*(P p s-m₁ p s*v)/(M p s*v-G p s) := by
  rw [Rhs,F,den,num,show M p s * -v + G p s = -(M p s*v-G p s) by ring,div_neg]
  ring

variable (h : marked (normalField p) 0 C)
include h

theorem upper : Envelope (U C) (fun s => F p s (U C s)) := by
  intro s t
  dsimp only
  obtain ⟨n,hn⟩ := support_exists h (hit_U h.2 s).2
  rw [(hit_U h.2 s).snd h hn]
  linarith only [(hit_U h.2 s).support_level hn,(between h.2 hn t).2]

theorem lower : Envelope (V C) (fun s => Rhs p s (V C s)) := by
  intro s t
  dsimp only
  obtain ⟨n,hn⟩ := support_exists h (hit_V h.2 s).2
  rw [Rhs,(hit_V h.2 s).snd h hn]
  linarith only [(hit_V h.2 s).support_level hn,(between h.2 hn t).1]

theorem deriv_U (s : ℝ) : HasDerivAt (U C) (F p s (U C s)) s := by
  refine (upper h).deriv ?_ _
  have hc := (upper h).continuous
  apply Continuous.div _ _ (fun t => (den_U h t).ne')
  · unfold num m₁ P; fun_prop
  unfold den M G; fun_prop

theorem deriv_V (s : ℝ) : HasDerivAt (V C) (Rhs p s (V C s)) s := by
  refine (lower h).deriv ?_ _
  have hc := (lower h).continuous
  apply Continuous.neg
  apply Continuous.div _ _ (fun t => (den_V h t).ne)
  · unfold num m₁ P; fun_prop
  unfold den M G; fun_prop

theorem bound_U (s : ℝ) :
    -1-slack C ≤ F p s (U C s) ∧ F p s (U C s) ≤ slack C := by
  obtain ⟨n,hn⟩ := support_exists h (hit_U h.2 s).2
  rw [(hit_U h.2 s).snd h hn]
  exact vertical h.2 hn

theorem bound_V (s : ℝ) :
    -slack C ≤ Rhs p s (V C s) ∧ Rhs p s (V C s) ≤ 1+slack C := by
  obtain ⟨n,hn⟩ := support_exists h (hit_V h.2 s).2
  rw [Rhs,(hit_V h.2 s).snd h hn]
  obtain ⟨ha,hb⟩ := vertical h.2 hn
  exact ⟨neg_le_neg hb,by linarith only [ha]⟩

theorem lip_U (s t : ℝ) : |U C s-U C t| ≤ (1+slack C)*|s-t| := by
  refine (upper h).lip (fun r => ?_) s t
  obtain ⟨ha,hb⟩ := bound_U h r
  rw [abs_le]
  constructor <;> linarith only [ha,hb]

theorem lip_V (s t : ℝ) : |V C s-V C t| ≤ (1+slack C)*|s-t| := by
  refine (lower h).lip (fun r => ?_) s t
  obtain ⟨ha,hb⟩ := bound_V h r
  rw [abs_le]
  constructor <;> linarith only [ha,hb]

end DH5.Chart
end
