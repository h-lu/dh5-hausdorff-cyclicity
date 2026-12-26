module

public import Solution.FlatIncoming

/-! ### The lower vertical chart. Its independent variable is −X/Y. -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5.Bottom

def W (C : Orbit) (t : ℝ) := rad C 0 (t,-1)

def g (p : Params) (t : ℝ) := p.δ - p.a₂*t + p.a₁*t^2 - p.a₀*t^3

def f (p : Params) (t w : ℝ) := -(1-t)*w + 1+p.a₂-p.a₁*t+p.a₀*t^2

def speed (p : Params) (t w : ℝ) := t^2+p.ε^2 - g p t/w

def F (p : Params) (t w : ℝ) := f p t w / speed p t w

def FW (p : Params) (t w : ℝ) :=
  (-(1-t)-F p t w * (g p t/w^2))/speed p t w

def FWW (p : Params) (t w : ℝ) :=
  -(2*FW p t w*(g p t/w^2) + F p t w*(-2*g p t/w^3))/speed p t w

def point (t w : ℝ) : Point := w⁻¹ • (t,(-1:ℝ))

variable {p : Params} {C : Orbit} {t w : ℝ}

theorem eval (p : Params) (t : ℝ) (hw : w ≠ 0) :
    (normalField p).eval (point t w) =
      (w^2)⁻¹ • (w*speed p t w-t*f p t w,f p t w) := by
  ext <;> dsimp [normalField,QuadField.eval,point,speed,f,g] <;> field_simp <;> ring

theorem angle (p : Params) (t : ℝ) (hw : w ≠ 0) :
    det2 (point t w) ((normalField p).eval (point t w)) = speed p t w/w^2 := by
  rw [eval p t hw]
  dsimp [point,det2]
  field_simp
  ring

theorem pos (h : inside C 0) (t : ℝ) : 0 < W C t :=
  (rad_hit h (v := (t,-1)) (by norm_num)).1

theorem hit (h : inside C 0) (t : ℝ) : point t (W C t) ∈ C := by
  simpa only [zero_add] using! (rad_hit h (v := (t,-1)) (by norm_num)).2

theorem U_eq (h : marked (normalField p) 0 C) (ht : 0 < t) :
    W C t = t * Chart.U C (-t⁻¹) := by
  have hu := Chart.pos_U h.2 (-t⁻¹)
  apply rad_unique h (mul_pos ht hu)
  rw [zero_add,show (t * Chart.U C (-t⁻¹))⁻¹ • (t,(-1:ℝ)) =
    Chart.point (-t⁻¹) (Chart.U C (-t⁻¹)) by
      ext <;> dsimp [Chart.point] <;> field_simp]
  exact (Chart.hit_U h.2 _).2

theorem V_eq (h : marked (normalField p) 0 C) (ht : t < 0) :
    W C t = -t * Chart.V C (-t⁻¹) := by
  have hv := Chart.pos_V h.2 (-t⁻¹)
  have ht₀ := ht.ne
  apply rad_unique h (mul_pos (neg_pos.mpr ht) hv)
  rw [zero_add,show (-t * Chart.V C (-t⁻¹))⁻¹ • (t,(-1:ℝ)) =
    Chart.point (-t⁻¹) (-Chart.V C (-t⁻¹)) by
      ext <;> dsimp [Chart.point] <;> field_simp]
  exact (Chart.hit_V h.2 _).2

theorem speed_pos (h : marked (normalField p) 0 C) (t : ℝ) : 0 < speed p t (W C t) := by
  have hp := hit h.2 t
  have ha := marked_rotation_zero h (Chart.zero p) (by exact one_pos) (Or.inl hp)
    (fun he => h.2.1 (he ▸ hp))
  rw [angle p t (pos h.2 t).ne',lt_div_iff₀ (sq_pos_of_pos (pos h.2 t)),zero_mul] at ha
  exact ha

theorem envelope (h : marked (normalField p) 0 C) : Envelope (W C) (fun t => F p t (W C t)) := by
  intro s t
  dsimp only
  obtain ⟨n,hn⟩ := support_exists h (hit h.2 s)
  have hv := hn.level
  have hw := pos h.2 s
  rw [sub_zero,point,form_smul,inv_mul_eq_div,div_eq_iff hw.ne',one_mul] at hv
  have hh := hn.tangent
  rw [eval p s hw.ne',form_smul,inv_mul_eq_div,div_eq_iff (pow_ne_zero _ hw.ne'),zero_mul] at hh
  dsimp [form] at hv hh
  have he : F p s (W C s) = n.1 := by
    rw [F,div_eq_iff (speed_pos h s).ne']
    apply mul_left_cancel₀ hw.ne'
    linear_combination -hh - f p s (W C s) * hv
  rw [he]
  have hb := hn.le_rad h.2 (t,-1)
  dsimp [form] at hb
  unfold W at *
  linarith only [hv,hb]

theorem deriv (h : marked (normalField p) 0 C) (t : ℝ) :
    HasDerivAt (W C) (F p t (W C t)) t := by
  apply (envelope h).deriv
  have hc := (envelope h).continuous
  apply Continuous.div _ _ (fun t => (speed_pos h t).ne')
  · unfold f; fun_prop
  have hne : ∀ t, W C t ≠ 0 := fun t => (pos h.2 t).ne'
  unfold speed g; fun_prop

end DH5.Bottom
end
