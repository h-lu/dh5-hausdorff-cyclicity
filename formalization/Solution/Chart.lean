module

public import Solution.Roots

/-! ### The signed reciprocal abscissa on the two projective charts -/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
namespace Chart

def m₁ (p : Params) (s : ℝ) := 1 - p.ε^2*s

def den (p : Params) (s u : ℝ) := M p s*u + G p s

def num (p : Params) (s u : ℝ) := m₁ p s*u + P p s

def point (s u : ℝ) : Point := u⁻¹ • ((1:ℝ),s)

def Hit (C : Orbit) (s u : ℝ) : Prop := u ≠ 0 ∧ point s u ∈ C

def U (C : Orbit) (s : ℝ) := rad C 0 (1,s)

def V (C : Orbit) (s : ℝ) := rad C 0 (-1,-s)

def slack (C : Orbit) := rad C 0 (0,1) + |rad C 0 (0,-1)-1|

theorem zero (p : Params) : (normalField p).eval 0 = 0 := by
  simp [normalField,QuadField.eval]

theorem M_ge (p : Params) (s : ℝ) : 1 ≤ M p s := le_add_of_nonneg_right (by positivity)

theorem M_pos (p : Params) (s : ℝ) : 0 < M p s := zero_lt_one.trans_le (M_ge p s)

theorem H_eq (p : Params) (s u : ℝ) :
    H p s = M p s * num p s u - m₁ p s * den p s u := by
  unfold H num den m₁; ring

theorem eval (p : Params) (s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    (normalField p).eval (point s u) =
      (u^2)⁻¹ • (num p s u, s*num p s u + den p s u) := by
  ext <;> dsimp [normalField,QuadField.eval,point,num,den,m₁,M,P,G] <;> field_simp <;> ring

theorem angle_eq (p : Params) (s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    det2 (point s u) ((normalField p).eval (point s u)) = den p s u / u^3 := by
  rw [eval p s hu]
  dsimp [det2,point]
  field_simp
  ring

variable {p : Params} {C : Orbit} {s u : ℝ}

theorem pos_U (h : inside C 0) (s : ℝ) : 0 < U C s :=
  (rad_hit h (v := (1,s)) (by simp)).1

theorem pos_V (h : inside C 0) (s : ℝ) : 0 < V C s :=
  (rad_hit h (v := (-1,-s)) (by norm_num)).1

theorem hit_U (h : inside C 0) (s : ℝ) : Hit C s (U C s) := by
  exact ⟨(pos_U h s).ne',by simpa only [zero_add] using! (rad_hit h (v := (1,s)) (by simp)).2⟩

theorem hit_V (h : inside C 0) (s : ℝ) : Hit C s (-V C s) := by
  refine ⟨(neg_neg_of_pos (pos_V h s)).ne,?_⟩
  have hh := (rad_hit h (v := (-1,-s)) (by norm_num)).2
  rw [zero_add] at hh
  rw [point,inv_neg,neg_smul,← smul_neg]
  exact hh

theorem Hit.cases_of_marked (hs : Hit C s u) (h : marked (normalField p) 0 C) :
    (0 < u ∧ u = U C s) ∨ (u < 0 ∧ u = -V C s) := by
  rcases lt_or_gt_of_ne hs.1 with hn|hp
  · right
    have hh : (0:Point) + (-u)⁻¹ • ((-1:ℝ),-s) ∈ C := by
      rw [zero_add,inv_neg,neg_smul,← smul_neg,Prod.neg_mk,neg_neg,neg_neg]
      exact hs.2
    exact ⟨hn,by rw [V,rad_unique h (neg_pos.mpr hn) hh,neg_neg]⟩
  · exact Or.inl ⟨hp,(rad_unique h hp (v := (1,s)) (by rw [zero_add]; exact hs.2)).symm⟩

theorem Hit.sign (hs : Hit C s u) (h : marked (normalField p) 0 C) :
    0 < den p s u * u := by
  have ha := marked_rotation_zero h (zero p) (by exact one_pos) (Or.inl hs.2)
    (fun e => h.2.1 (e ▸ hs.2))
  rw [angle_eq p s hs.1] at ha
  have hb := mul_pos ha (show 0 < u^4 from by have := hs.1; positivity)
  rwa [show den p s u / u ^ 3 * u ^ 4 = den p s u * u by
    have := hs.1; field_simp] at hb

theorem den_U (h : marked (normalField p) 0 C) (s : ℝ) : 0 < den p s (U C s) :=
  pos_of_mul_pos_left ((hit_U h.2 s).sign h) (pos_U h.2 s).le

theorem den_V (h : marked (normalField p) 0 C) (s : ℝ) : den p s (-V C s) < 0 :=
  neg_of_mul_pos_left ((hit_V h.2 s).sign h) (neg_nonpos.mpr (pos_V h.2 s).le)

theorem Hit.support_level (hs : Hit C s u) {n : Point}
    (hn : Support (normalField p) C 0 (point s u) n) :
    n.1 + n.2*s = u := by
  have he := hn.level
  rw [sub_zero,point,form_smul] at he
  simp only [form,mul_one] at he
  have := hs.1
  field_simp at he
  exact he

theorem Hit.ode (hs : Hit C s u) {n : Point}
    (hn : Support (normalField p) C 0 (point s u) n) :
    u * num p s u + n.2 * den p s u = 0 := by
  have hh := hn.tangent
  rw [eval p s hs.1,form_smul] at hh
  have he := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (pow_ne_zero _ hs.1))
  dsimp [form] at he
  linear_combination he - num p s u * hs.support_level hn

theorem slack_nonneg (h : inside C 0) : 0 ≤ slack C :=
  add_nonneg (rad_nonneg h _) (abs_nonneg _)

theorem vertical {n z : Point} (h : inside C 0)
    (hn : Support (normalField p) C 0 z n) : -1-slack C ≤ n.2 ∧ n.2 ≤ slack C := by
  have ha := hn.le_rad h (0,1)
  have hb := hn.le_rad h (0,-1)
  simp [form] at ha hb
  have hc := le_abs_self (rad C 0 (0,-1)-1)
  unfold slack
  exact ⟨by linarith only [hb,hc,rad_nonneg h (0,1)],ha.trans (le_add_of_nonneg_right (abs_nonneg _))⟩

theorem angle_vertical {C : Orbit} (h : marked (normalField p) 0 C)
    (hp : 0 < p.ε) :
    ∃ D, marked (beforeStretch p) m₀ D ∧ slack C ≤ Gauge.spread D m₀ := by
  let B := diagonal p.ε⁻¹ 1 (inv_ne_zero hp.ne') one_ne_zero
  let T := affine m₀ B
  have he : beforeStretch p = (normalField p).pushforward T 1 :=
    eq_push (fun w => by rw [one_smul]; exact Pre.shift hp w)
  have hd : marked (beforeStretch p) m₀ (T '' C) := by
    have hz : T 0 = m₀ := by simp [T]
    rw [he,← hz]
    exact (marked_push T zero_lt_one).mpr h
  have hv (y : ℝ) (hy : y ≠ 0) : rad (T '' C) m₀ (0,y) = rad C 0 (0,y) := by
    obtain ⟨hr,hh⟩ := rad_hit h.2 (v := (0,y)) (by simp [hy])
    refine rad_unique hd hr ⟨_,hh,?_⟩
    simp [T,B]
  refine ⟨T '' C,hd,?_⟩
  rw [Gauge.spread,slack,hv 1 one_ne_zero,hv (-1) (by norm_num)]
  linarith only [rad_nonneg hd.2 (1,0),rad_nonneg hd.2 (-1,0)]

theorem slack_tendsto {p : ℕ → Params} {C : ℕ → Orbit} (hp : normalized p)
    (h : ∀ n, marked (normalField (p n)) 0 (C n)) :
    Tendsto (fun n => slack (C n)) atTop (𝓝 0) := by
  choose D hd hb using fun n => angle_vertical (h n) (hp.1 n)
  exact squeeze_zero' (Eventually.of_forall fun n => slack_nonneg (h n).2)
    (Eventually.of_forall hb) (Gauge.tends (D := D) (z := fun _ => m₀) hp.before
      tendsto_const_nhds (Eventually.of_forall fun n => ⟨hd n,Pre.zero (p n)⟩))

end Chart
end DH5
end
