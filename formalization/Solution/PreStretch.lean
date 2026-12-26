module

public import Solution.RadialLimit

/-! ### Angular and supporting inequalities before the stretch -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
namespace Pre
variable {p : Params} {C : Orbit}

def A (p : Params) (w : Point) : Point := (w.1 - p.ε*w.2, p.ε*w.1 + w.2)

def Q (p : Params) (w : Point) : Point :=
  (w.1*w.2 - (p.δ/p.ε)*w.2^2,
    p.a₀*p.ε^2*w.1^2 + p.a₁*p.ε*w.1*w.2 + (1+p.a₂)*w.2^2)

theorem zero (p : Params) : (beforeStretch p).eval m₀ = 0 := by
  ext <;> dsimp [beforeStretch,m₀,QuadField.eval] <;> ring

theorem linear (p : Params) (w : Point) : (beforeStretch p).fderivCLM m₀ w = A p w := by
  ext <;> dsimp [beforeStretch,m₀,A,QuadField.fderivCLM_apply] <;> ring

theorem quadratic (p : Params) (w : Point) : quad (beforeStretch p) w = Q p w := by
  ext <;> dsimp [quad,beforeStretch,Q]; ring

theorem shift (hp : 0 < p.ε) (w : Point) :
    let B := diagonal p.ε⁻¹ 1 (inv_ne_zero hp.ne') one_ne_zero
    (beforeStretch p).eval (m₀ + B w) = B ((normalField p).eval w) := by
  simp only [diagonal_apply]
  ext <;> dsimp [beforeStretch,normalField,m₀,QuadField.eval] <;> field_simp <;> ring

theorem exists_marked (hp : 0 < p.ε) (h : ∃ C, marked (normalField p) 0 C) :
    ∃ C, marked (beforeStretch p) m₀ C := by
  let B := diagonal p.ε⁻¹ 1 (inv_ne_zero hp.ne') one_ne_zero
  let T := affine m₀ B
  have he : beforeStretch p = (normalField p).pushforward T 1 :=
    eq_push (fun w => by rw [one_smul]; exact shift hp w)
  obtain ⟨D,hD⟩ := h
  have hz : T 0 = m₀ := by simp [T]
  refine ⟨T '' D, ?_⟩
  rw [he,← hz]
  exact (marked_push T zero_lt_one).mpr hD

theorem detA (p : Params) (w : Point) : det2 w (A p w) = p.ε * sizeSq w := by
  dsimp [A,sizeSq,det2]; ring

theorem A_neg (p : Params) (w : Point) : A p (-w) = -A p w := by
  ext <;> dsimp [A]; all_goals ring

theorem Q_neg (p : Params) (w : Point) : Q p (-w) = Q p w := by
  ext <;> dsimp [Q]; all_goals ring

theorem angular (hp : 0 < p.ε) (h : marked (beforeStretch p) m₀ C)
    {w : Point} (hw : w ≠ 0) :
    0 < p.ε * sizeSq w * rad C m₀ w + det2 w (Q p w) := by
  let r := rad C m₀ w
  obtain ⟨hr,hh⟩ := rad_hit h.2 hw
  have ha := marked_rotation h (zero p) (Or.inl hh)
    (show m₀ + r⁻¹ • w ≠ m₀ by
      intro he
      exact h.2.1 (he ▸ hh))
  have hk : (asField (beforeStretch p)).Y.dx m₀ = p.ε := by
    dsimp [asField,FourCycles.Poly.dx,beforeStretch,m₀]; ring
  rw [hk,add_sub_cancel_left,eval_add,zero,zero_add,map_smul,quad_smul,linear,quadratic] at ha
  have hl := pos_of_mul_pos_right ha hp.le
  have he (u v : Point) :
      det2 (r⁻¹ • w) (r⁻¹ • u + (r⁻¹)^2 • v) = (r * det2 w u + det2 w v) / r^3 := by
    have hr' : 0 < r := hr
    dsimp [det2]; field_simp; ring
  rw [he,detA,mul_comm r] at hl
  exact (div_pos_iff_of_pos_right (pow_pos hr 3)).mp hl

theorem angular_poly (hp : 0 < p.ε) (h : marked (beforeStretch p) m₀ C)
    {x y : ℝ} (hw : (x,y) ≠ (0:Point)) :
    0 < (x^2+y^2)*rad C m₀ (x,y) + p.a₀*p.ε*x^3 + p.a₁*x^2*y +
      p.a₂/p.ε*x*y^2 + p.δ/p.ε^2*y^3 := by
  apply pos_of_mul_pos_right _ hp.le
  convert angular hp h hw using 1
  dsimp [sizeSq,det2,Q]
  field_simp
  ring

theorem support (h : marked (beforeStretch p) m₀ C) {w : Point} (hw : w ≠ 0) :
    ∃ n : Point, form n w = rad C m₀ w ∧ |n.1| ≤ Gauge.spread C m₀ ∧
      -1-Gauge.spread C m₀ ≤ n.2 ∧ n.2 ≤ Gauge.spread C m₀ ∧
      rad C m₀ w * form n (A p w) + form n (Q p w) = 0 := by
  obtain ⟨n,hn,hl,hd⟩ := rad_support h hw (zero p)
  obtain ⟨h₁,h₂,h₃⟩ := Gauge.slope_bounds h.2 hl
  rw [linear,quadratic] at hd
  exact ⟨n,hn,h₁,h₂,h₃,hd⟩

/-- Working bounds valid on a tail of every sequence in Lemma 2.3. -/
structure Good (p : Params) (C : Orbit) : Prop where
  eps : 0 < p.ε
  orbit : marked (beforeStretch p) m₀ C
  small : p.ε < 1/40
  spread : Gauge.spread C m₀ ≤ 1
  d : |p.δ/p.ε| ≤ 1/2
  a : |p.a₀*p.ε^2| ≤ 1/8
  b : |p.a₁*p.ε| ≤ 1/8
  c : |p.a₂| ≤ 1/8

theorem good_tail {p : ℕ → Params} (hp : normalized p)
    (h : ∀ n, ∃ C, marked (normalField (p n)) 0 C) :
    ∃ D : ℕ → Orbit, Tendsto (fun n => Gauge.spread (D n) m₀) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Good (p n) (D n) := by
  choose D hd using fun n => exists_marked (hp.1 n) (h n)
  have hs := Gauge.tends (D := D) (z := fun _ => m₀) hp.before tendsto_const_nhds
    (Eventually.of_forall fun n => ⟨hd n,zero (p n)⟩)
  obtain ⟨ha,hb,hc,hδ⟩ := hp.small
  refine ⟨D,hs,?_⟩
  have bound {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ n in atTop, |f n| ≤ r :=
    (hf.abs.eventually (gt_mem_nhds (by simpa using hr : |(0:ℝ)| < r))).mono fun _ h' => le_of_lt h'
  filter_upwards [hp.2.1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/40)),
    hs.eventually (gt_mem_nhds zero_lt_one),bound hδ (1/2) (by norm_num),
    bound ha (1/8) (by norm_num), bound hb (1/8) (by norm_num),
    bound hc (1/8) (by norm_num)] with n h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨hp.1 n,hd n,h₁,le_of_lt h₂,h₃,h₄,h₅,h₆⟩

theorem Good.delta_pos (hg : Good p C) : 0 < p.δ := by
  have hw : ((0:ℝ), (1:ℝ)) ≠ (0:Point) := by simp
  obtain ⟨n,hn,h₁,_,_,hd⟩ := support hg.orbit hw
  have ha := angular hg.eps hg.orbit hw
  have hr := (rad_hit hg.orbit.2 hw).1
  simp [det2,Q,A,form,sizeSq] at ha hn hd
  rw [hn] at hd
  by_contra! he
  have hδ := div_nonpos_of_nonpos_of_nonneg he hg.eps.le
  have hu := (abs_le.mp h₁).2.trans hg.spread
  have h₂ := (abs_le.mp hg.c).1
  have hh := mul_le_mul_of_nonneg_right hu ha.le
  have hz := mul_lt_mul_of_pos_right hg.small hr
  linarith only [hh,hδ,hz,hd,mul_le_mul_of_nonneg_right h₂ hr.le,hr,sq_nonneg (rad C m₀ (0,1))]
end Pre
end DH5
end
