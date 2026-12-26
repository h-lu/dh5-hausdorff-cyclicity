module

public import Solution.SpinGap

/-! ### A common rotation range, an empty lower boundary and two test angles -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

theorem negative_end {R : ℝ} (hr : 0 < R) (hr' : R < Real.pi) :
    ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → ∀ σ, sense σ → ∀ C,
      ¬ oriented (spin X σ (-R)) m σ C := by
  refine (choices_iff (P := localZero) (Q := fun q => ∀ σ, sense σ → ∀ C,
    ¬ oriented (spin q.1 σ (-R)) q.2 σ C)).mp ?_
  let l := choices (𝓝 base) localZero
  have hx : Tendsto Prod.fst l (𝓝 base) := choices_fst
  have hm := (mark_limit hx choices_prop).1
  have hl (σ : ℝ) (hs : sense σ) :
      ∀ᶠ q in l, σ * twist (spin q.1 σ (-R)) q.2 < 0 := by
    have hv := (cont_fderiv_eval.tendsto (base,m₀,(1,0))).comp
      (hx.prodMk_nhds (hm.prodMk_nhds tendsto_const_nhds))
    have hh : Tendsto (fun q => σ * twist (spin q.1 σ (-R)) q.2) l
        (𝓝 (σ * (turnVec (σ * -R) (base.fderivCLM m₀ (1,0))).2)) := by
      simp only [twist_eq,spin,rotate_deriv,turnVec]
      exact ((hv.fst_nhds.const_mul _).add (hv.snd_nhds.const_mul _)).const_mul σ
    apply hh.eventually_lt_const
    have hp := Real.sin_pos_of_pos_of_lt_pi hr hr'
    rcases hs with rfl|rfl <;>
      simp [turnVec,QuadField.fderivCLM_apply,base,m₀,hp]
  filter_upwards [hl 1 (.inl rfl),hl (-1) (.inr rfl),show ∀ᶠ q in l, localZero q.1 q.2 from
    choices_prop] with q hp hn hz σ hs C hc
  have he := hc.twist_pos (rotated_zero hz.1 _)
  rcases hs with rfl|rfl
  · exact hp.not_ge he.le
  exact hn.not_ge he.le

structure Room (X : QuadField) (m : Point) (R : ℝ) : Prop where
  positive : 0 < R
  radius : R ≤ 1/8
  zero : localZero X m
  inner : ∀ σ, sense σ → ∃ θ ∈ Ioo 0 R, ¬ nonattracting (spin X σ θ) m
  start : ∀ σ, sense σ → ∀ C, ¬ oriented (spin X σ (-R)) m σ C
  outer : ∀ σ, sense σ → ∃ U, R < U ∧ U+R < Real.pi ∧
    (∀ C, oriented (spin X σ U) m σ C → floquetMultiplier (spin X σ U) C < 1) ∧
    (∀ β ∈ Icc (-R) U, ∀ C, oriented (spin X σ β) m σ C → SmallRadius (rad C m)) ∧
    (∀ β ∈ Icc (-R) U, ∀ C, oriented (spin X σ β) m σ C →
      floquetMultiplier (spin X σ β) C = 1 → Bent (spin X σ β) m C)

theorem room_exists :
    ∃ R > 0, ∀ᶠ X in 𝓝 base, ∀ m, localZero X m → Room X m R := by
  obtain ⟨δ,hδ,hh⟩ := rotation_nbhd (small_radii.and neutral_bend)
  obtain ⟨r,hr,ha,hb,hc,he⟩ := free_scale δ hδ
  have hp : 0 < 3*r := by positivity
  refine ⟨3*r,hp,?_⟩
  filter_upwards [negative_end hp (by linarith),he,Metric.ball_mem_nhds base hδ]
    with X hn hk hx m hm
  rw [Metric.mem_ball,dist_eq_norm] at hx
  refine ⟨hp,by linarith,hm,?_,hn m hm,?_⟩
  · intro σ hs
    obtain ⟨θ,hθ,ht⟩ := hk m hm σ hs r (by linarith) (by linarith)
    exact ⟨θ,⟨by linarith [hθ.1],by linarith [hθ.2]⟩,ht⟩
  intro σ hs
  obtain ⟨U,hu,ht⟩ := hk m hm σ hs (4*r) (by linarith) (by linarith)
  have hg (β : ℝ) (h : β ∈ Icc (-(3*r)) U) : |σ*β| < δ := by
    rw [hs.abs_mul,abs_lt]; constructor <;> linarith [h.1,h.2,hu.2]
  have hd (β : ℝ) (hβ : β ∈ Icc (-(3*r)) U) (C : Orbit)
      (hd : oriented (spin X σ β) m σ C) (he : floquetMultiplier (spin X σ β) C = 1) :=
    (hh X hx _ (hg β hβ)).2 m (hm.rotate _) C hd.1 he
  refine ⟨U,by linarith [hu.1],by linarith [hu.2],?_,
    fun β hβ C h => (hh X hx _ (hg _ hβ)).1 m (hm.rotate _) C h.1,hd⟩
  intro C h
  by_contra! hμ
  apply ht
  refine ⟨C,?_,h.1.2,hμ⟩
  rcases hμ.eq_or_lt with he|he
  · exact ((hd U ⟨by linarith [hu.1],le_rfl⟩ C h he.symm).double h.1 he.symm).1
  exact (simple_of_ne h.1.1 he.ne').1

end DH5
end
