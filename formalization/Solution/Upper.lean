module

public import Solution.Validation

/-! ### Reciprocal height on the upper vertical chart -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Upper

open Chart

def W (C : Orbit) (s : ℝ) := rad C 0 (-s,1)
def f (p : Params) (s w : ℝ) := (1-s)*w+1+p.a₂-p.a₁*s+p.a₀*s^2
def D (p : Params) (s w : ℝ) := Bottom.g p s + (s^2+p.ε^2)*w
def point (s w : ℝ) : Point := w⁻¹ • (-s,(1:ℝ))
def F (p : Params) (s w : ℝ) := -(w*f p s w)/D p s w

variable {p : Params} {C : Orbit} {s w : ℝ}

theorem eval (p : Params) (s : ℝ) (hw : w ≠ 0) :
    (normalField p).eval (point s w) =
      (w^2)⁻¹ • (-(s*f p s w+D p s w),f p s w) := by
  ext <;> dsimp [normalField,QuadField.eval,point,D,f,Bottom.g] <;> field_simp <;> ring

theorem angle (p : Params) (s : ℝ) (hw : w ≠ 0) :
    det2 (point s w) ((normalField p).eval (point s w)) = D p s w/w^3 := by
  rw [eval p s hw]
  dsimp [point,det2]
  field_simp
  ring

theorem pos (h : inside C 0) (s : ℝ) : 0 < W C s :=
  (rad_hit h (v := (-s,1)) (by norm_num)).1

theorem hit (h : inside C 0) (s : ℝ) : point s (W C s) ∈ C := by
  simpa only [zero_add] using! (rad_hit h (v := (-s,1)) (by norm_num)).2

theorem U_eq (h : marked (normalField p) 0 C) (hs : s < 0) :
    W C s = -s * U C (-s⁻¹) := by
  have hu := pos_U h.2 (-s⁻¹)
  apply rad_unique h (mul_pos (neg_pos.mpr hs) hu)
  rw [zero_add,show (-s * U C (-s⁻¹))⁻¹ • (-s,(1:ℝ)) =
    Chart.point (-s⁻¹) (U C (-s⁻¹)) by
      ext <;> dsimp [Chart.point] <;> field_simp [hs.ne]]
  exact (hit_U h.2 _).2

theorem V_eq (h : marked (normalField p) 0 C) (hs : 0 < s) :
    W C s = s * V C (-s⁻¹) := by
  have hv := pos_V h.2 (-s⁻¹)
  apply rad_unique h (mul_pos hs hv)
  rw [zero_add,show (s * V C (-s⁻¹))⁻¹ • (-s,(1:ℝ)) =
    Chart.point (-s⁻¹) (-V C (-s⁻¹)) by
      ext <;> dsimp [Chart.point] <;> field_simp [hs.ne]]
  exact (hit_V h.2 _).2

theorem one (h : marked (normalField p) 0 C) : W C 1 = V C (-1) := by
  rw [V_eq h one_pos,inv_one,one_mul]

theorem speed (h : marked (normalField p) 0 C) (s : ℝ) : 0 < D p s (W C s) := by
  have hp := hit h.2 s
  have ha := marked_rotation_zero h (zero p) one_pos (Or.inl hp)
    (fun he => h.2.1 (he ▸ hp))
  rw [angle p s (pos h.2 s).ne',lt_div_iff₀ (pow_pos (pos h.2 s) _),zero_mul] at ha
  exact ha

theorem envelope (h : marked (normalField p) 0 C) : Envelope (W C) (fun s => F p s (W C s)) := by
  intro s t
  dsimp only
  obtain ⟨n,hn⟩ := support_exists h (hit h.2 s)
  have hv := hn.level
  have hw := pos h.2 s
  rw [sub_zero,point,form_smul,inv_mul_eq_div,div_eq_iff hw.ne',one_mul] at hv
  have hh := hn.tangent
  rw [eval p s hw.ne',form_smul,inv_mul_eq_div,div_eq_iff (pow_ne_zero _ hw.ne'),zero_mul] at hh
  dsimp [form] at hv hh
  have he : F p s (W C s) = -n.1 := by
    rw [F,div_eq_iff (speed h s).ne']
    linear_combination f p s (W C s) * hv - hh
  rw [he]
  have hb := hn.le_rad h.2 (-t,1)
  dsimp [form] at hb
  unfold W at *
  linarith only [hv,hb]

theorem ode (h : marked (normalField p) 0 C) (s : ℝ) :
    HasDerivAt (W C) (F p s (W C s)) s := by
  apply (envelope h).deriv
  have hc := (envelope h).continuous
  apply Continuous.div _ _ (fun t => (speed h t).ne') <;> simp only [f,D,Bottom.g] <;> fun_prop

end DH5.Upper
end
