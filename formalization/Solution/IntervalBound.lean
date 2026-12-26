module

public import Solution.WindowObstruction

/-! ### The length of a rotation interval with nonattracting marked cycles -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5

open Window

theorem interval_bound : IntervalBound := by
  intro ξ hξ
  obtain ⟨δ,hδ,hu⟩ := neighborhood
  obtain ⟨η,hη,hd,he,hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and
    (((eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds).and
      (clear hξ)))).exists
  refine ⟨η,hη,?_⟩
  intro X m I hx hm hc hn hb hw hs
  have htest (β : ℝ) (h : β ∈ I) := hu X (hx.trans hd) m hm β ((hb β h).trans hd) (hs β h)
  have ha : BddAbove (ratios X m I) := by
    refine ⟨1/24,?_⟩
    rintro _ ⟨β,hβ,rfl⟩
    exact (htest β hβ).2.1.le
  have hle (β : ℝ) (h : β ∈ I) : ratio (rotate X β) m ≤ sSup (ratios X m I) :=
    le_csSup ha (mem_image_of_mem _ h)
  obtain ⟨b,hb'⟩ := hn
  refine ⟨ha,(htest b hb').1.trans_le (hle b hb'),?_⟩
  by_contra! h
  obtain ⟨hd',hi⟩ := Window.contains hc ⟨b,hb'⟩ hw hb
  have hl := Real.log_nonpos (show 0 ≤ span I from (sub_pos.mpr hw).le)
    (by linarith only [he,hd'])
  exact hh X m I ⟨hx,hm,⟨sub_pos.mpr hw,hd'⟩,fun j => hb _ (hi j),
    fun j => (htest _ (hi j)).2.2,
    fun j => h.trans (mul_le_mul_of_nonpos_right (hle _ (hi j)) hl)⟩

end DH5
end
