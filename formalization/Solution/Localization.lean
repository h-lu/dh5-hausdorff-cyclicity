module

public import Solution.Convergence

/-!
### Detecting enclosure in the original axes

Three fixed points of the graphic suffice. In homogeneous coordinates
the strict separation test is continuous even at the equatorial point.
Compactness of the unit normal sphere makes the test uniform.
-/

@[expose] public section
noncomputable section
open Set Filter Topology I41
namespace DH5
namespace Triangle
abbrev Data := Point × Space × Space × Space

def height (n m : Point) (q : Space) :=
  form n (q 0 - q 2 * m.1, q 1 - q 2 * m.2)

theorem height_j (n m p : Point) : height n m (j p) = j p 2 * form n (p-m) := by
  rw [height,(j_affine p).1,(j_affine p).2]
  dsimp [form]; ring

def ref : Data := (m₀,j (-2,0),j (2,0),vec 0 1 0)

def test (x : Data) (n : Point) :=
  max (max (height n x.1 x.2.1) (height n x.1 x.2.2.1)) (height n x.1 x.2.2.2)

theorem cont_test : Continuous (fun q : Data × Point => test q.1 q.2) := by
  unfold test height form
  dsimp only
  fun_prop

theorem test_pos (n : Point) (hn : n ≠ 0) : 0 < test ref n := by
  simp only [test,ref,height_j,lt_max_iff]
  by_cases h : 0 < n.2
  · right
    simpa [height,form] using h
  left
  have h₂ := le_of_not_gt h
  rcases lt_trichotomy n.1 0 with h₁|h₁|h₁
  · left
    apply mul_pos (j_height _)
    dsimp [form,m₀]
    linarith
  · have hh := h₂.lt_of_ne (fun e => hn (Prod.ext h₁ e))
    left
    apply mul_pos (j_height _)
    dsimp [form,m₀]
    linarith
  · right
    apply mul_pos (j_height _)
    dsimp [form,m₀]
    linarith

theorem uniform :
    ∃ ρ > 0, ∀ x : Data, dist x ref < ρ → ∀ n : Point, n ≠ 0 → 0 < test x n := by
  have h : ∀ᶠ x in 𝓝 ref, ∀ n ∈ Metric.sphere (0:Point) 1, 0 < test x n := by
    apply (isCompact_sphere (0:Point) 1).eventually_forall_of_forall_eventually
    intro n hn
    have he : n ≠ 0 := by rintro rfl; simp at hn
    exact (cont_test.tendsto (ref,n)).eventually (lt_mem_nhds (test_pos n he))
  obtain ⟨ρ,hρ,hu⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ρ,hρ,fun x hx n hn => ?_⟩
  have hnn := norm_pos_iff.mpr hn
  have he := hu hx (‖n‖⁻¹ • n)
    (by simp [norm_smul,inv_mul_cancel₀ hnn.ne'])
  have hf (q : Space) : height (‖n‖⁻¹ • n) x.1 q = ‖n‖⁻¹ * height n x.1 q := form_scale _ _ _
  simp only [test,hf,lt_max_iff] at he ⊢
  exact he.imp (Or.imp (fun h => pos_of_mul_pos_right h (inv_pos.mpr hnn).le)
    (fun h => pos_of_mul_pos_right h (inv_pos.mpr hnn).le))
    (fun h => pos_of_mul_pos_right h (inv_pos.mpr hnn).le)

theorem hit_of_test {X : QuadField} {C : Orbit} {m : Point} (hC : IsPeriodicOrbit X C)
    {a b c : Point} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h : ∀ n : Point, n ≠ 0 → 0 < test (m,j a,j b,j c) n) : inside C m := by
  obtain ⟨γ,rfl⟩ := exists_loop hC
  apply (Disk.strict_iff_inside γ).mp
  intro B
  let n : Point := (-B.v.2,B.v.1)
  have hn : n ≠ 0 := by
    intro e
    exact B.nonzero (Prod.ext (congrArg Prod.snd e) (neg_eq_zero.mp (congrArg Prod.fst e)))
  have go {p : Point} (hp : p ∈ range γ.z) (hh : 0 < height n m (j p)) :
      ∃ s, B.y m < B.y (γ.z s) := by
    rw [height_j] at hh
    have hf := pos_of_mul_pos_right hh (j_height p).le
    obtain ⟨t,rfl⟩ := hp
    refine ⟨t,sub_pos.mp ?_⟩
    rw [← B.y_sub]
    dsimp [n,form] at hf
    dsimp [FourCycles.Frame.y,FourCycles.wedge]
    linarith only [hf]
  have hu := h n hn
  simp only [test,lt_max_iff] at hu
  exact hu.elim (fun u => u.elim (go ha) (go hb)) (go hc)

theorem converse :
    ∃ ρ > 0, ∀ X : QuadField, ∀ C m, IsPeriodicOrbit X C →
      dist m m₀ < ρ → gap C < ρ → inside C m := by
  obtain ⟨ρ,hρ,hu⟩ := uniform
  refine ⟨ρ,hρ,fun X C m hC hm hg => ?_⟩
  have close (q : Space) (hq : q ∈ graphic) : ∃ p ∈ C, dist (j p) q < ρ := by
    obtain ⟨_,⟨p,hp,rfl⟩,hd⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' hq hg (image_facts hC).2.2
    exact ⟨p,hp,hd⟩
  have ge (x : ℝ) : j (x,0) ∈ graphic :=
    Or.inl (subset_closure (mem_image_of_mem _ (show (x,(0:ℝ)) ∈ {p : Point | p.2 = 0} from rfl)))
  have gn : vec 0 1 0 ∈ graphic := by
    right
    exact ⟨Real.pi/2, ⟨by positivity,by linarith [Real.pi_pos]⟩,by simp⟩
  obtain ⟨a,ha,h₁⟩ := close _ (ge (-2))
  obtain ⟨b,hb,h₂⟩ := close _ (ge 2)
  obtain ⟨c,hc,h₃⟩ := close _ gn
  apply hit_of_test hC ha hb hc
  apply hu
  simpa only [ref,Prod.dist_eq,max_lt_iff] using And.intro hm (And.intro h₁ (And.intro h₂ h₃))
end Triangle

theorem uniform_iff :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc (0 : ℝ) ρ₀, ∀ᶠ X in 𝓝 base,
      ∃ m, source X m ∧ ∀ C, IsPeriodicOrbit X C → (gap C < ρ ↔ inside C m) := by
  obtain ⟨ρ₀,hρ₀,h⟩ := Triangle.converse
  obtain ⟨M,hM,ha,hs⟩ := source_continuation
  have hm : Tendsto M (𝓝 base) (𝓝 m₀) := hM ▸ ha.continuousAt.tendsto
  refine ⟨ρ₀,hρ₀,fun ρ hρ => ?_⟩
  filter_upwards [uniform_gap ρ hρ.1,hs,Metric.tendsto_nhds.mp hm ρ₀ hρ₀] with X hx hs' hm'
  obtain ⟨m,h₁,h₂⟩ := hx
  have he := hs'.unique h₁.1
  subst m
  exact ⟨M X,hs',fun C hC => ⟨fun hg => h X C (M X) hC hm' (hg.trans_le hρ.2),
    fun hi => h₂ C ⟨hC,hi⟩⟩⟩

/-- Proposition 2.2 including the stationary curve and analytic continuation. -/
theorem localization : Localization := by
  obtain ⟨ρ,hρ,hu⟩ := uniform_iff
  exact ⟨graphic_jordan,graphic_zero,fun _ _ h => image_facts h,source_continuation,
    fun r hr => eventually_ball (uniform_gap r hr),
    ρ,hρ,fun r hr => eventually_ball (hu r hr)⟩
end DH5
end
