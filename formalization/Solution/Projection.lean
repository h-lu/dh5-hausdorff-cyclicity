module

public import Solution.Response

/-! ### Exact autonomous comparison orbit with prescribed terminal point -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Track

open Scalar

def tube (x : ℝ → ℝ) (T b : ℝ) : Set Point :=
  {p | p.1 ∈ Icc (-T) 0 ∧ |p.2-x (-p.1)| ≤ decay (16*b) (-p.1)}

variable {x f B : ℝ → ℝ} {T b : ℝ}

theorem tube_compact (hc : ContinuousOn x (Icc 0 T)) (hb : 0 < b) :
    IsCompact (tube x T b) := by
  have hx : ContinuousOn (fun t => x (-t)) (Icc (-T) 0) :=
    hc.comp continuous_neg.continuousOn (fun _ ht => ⟨neg_nonneg.mpr ht.2,neg_le.mp ht.1⟩)
  let K := Icc (-T) 0 ×ˢ Icc (-(16*b)) (16*b)
  let g := fun p : Point => (p.1,x (-p.1)+p.2)
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hd : ContinuousOn g K :=
    continuousOn_fst.prodMk ((hx.comp continuousOn_fst (show MapsTo (@Prod.fst ℝ ℝ) K (Icc (-T) 0) from fun _ h => h.1)).add continuousOn_snd)
  have hm : MapsTo (@Prod.fst ℝ ℝ) (g '' K) (Icc (-T) 0) := by
    rintro _ ⟨p,hp,rfl⟩; exact hp.1
  have hu : ContinuousOn (fun p : Point => |p.2 - x (-p.1)|) (g '' K) :=
    (continuousOn_snd.sub (hx.comp continuousOn_fst hm)).abs
  have hv : ContinuousOn (fun p : Point => decay (16*b) (-p.1)) (g '' K) := by
    unfold decay; fun_prop
  have he : tube x T b = {p : Point | p ∈ g '' K ∧ |p.2-x (-p.1)| ≤ decay (16*b) (-p.1)} := by
    ext p
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨hm h.1,h.2⟩⟩
    exact ⟨(p.1,p.2-x (-p.1)),⟨h.1,abs_le.mp (h.2.trans
      (decay_le (by positivity) (neg_nonneg.mpr h.1.2)))⟩,by simp [g]⟩
  rw [he]
  exact (hk.image_of_continuousOn hd).of_isClosed_subset
    ((hk.image_of_continuousOn hd).isClosed.isClosed_le hu hv) fun _ h => h.1

structure Tracking (x f B : ℝ → ℝ) (T b : ℝ) : Prop where
  time : 0 ≤ T
  width : 0 < b
  ode : ∀ t ∈ Icc 0 T, HasDerivAt x (f t) t
  nice : ∀ t ∈ Icc 0 T, ∀ y, |y-x t| ≤ decay (16*b) t → ContDiffAt ℝ 1 B y
  error : ∀ t ∈ Icc 0 T, ∀ y, |y-x t| ≤ decay (16*b) t →
    |f t-B y| ≤ decay b t + |y-x t|/8

theorem inside_right {u v : ℝ → ℝ} {a c d : ℝ} (hu : HasDerivAt u c a) (hv : HasDerivAt v d a)
    (h : |u a| ≤ v a) (h' : |c| < d) : ∀ᶠ t in 𝓝[>] a, |u t| ≤ v t := by
  have h₁ := after_pos (hv.sub hu) (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) h'))
  have h₂ := after_pos (hv.add hu) (by linarith only [(neg_le_abs c).trans_lt h'])
  filter_upwards [h₁,h₂] with t ht ht'
  simp only [Pi.sub_apply,Pi.add_apply] at ht ht'
  rw [abs_le]
  constructor <;> linarith only [ht,ht',(abs_le.mp h).1,(abs_le.mp h).2]

theorem Tracking.project (h : Tracking x f B T b) :
    ∃ y : ℝ → ℝ, y T = x T ∧ ∀ t ∈ Icc 0 T, |y t - x t| ≤ decay (16*b) t ∧
      HasDerivAt y (B (y t)) t := by
  have hb := h.width
  have hi := neg_nonpos.mpr h.time
  have hc : ContinuousOn x (Icc 0 T) := fun t ht => (h.ode t ht).continuousAt.continuousWithinAt
  have hr : ∀ z ∈ tube x T b, DRR.Scalar.Nice (fun _ r => -B r) z := by
    intro z hz
    have ht : -z.1 ∈ Icc 0 T := ⟨neg_nonneg.mpr hz.1.2,neg_le.mp hz.1.1⟩
    exact ((h.nice _ ht _ hz.2).comp z contDiffAt_snd).neg
  have hx : (-T,x T) ∈ tube x T b :=
    ⟨left_mem_Icc.mpr hi,by simp only [neg_neg,sub_self,abs_zero]; exact (decay_pos (by positivity) _).le⟩
  have hs (t : ℝ) (ht : t ∈ Ico (-T) 0) (u : ℝ → ℝ) (hu : (t,u t) ∈ tube x T b)
      (hd : HasDerivAt u (-B (u t)) t) : ∀ᶠ s in 𝓝[>] t, (s,u s) ∈ tube x T b := by
    have ht' : -t ∈ Icc 0 T := ⟨neg_nonneg.mpr ht.2.le,neg_le.mp ht.1⟩
    have hd' := (h.ode _ ht').comp t (hasDerivAt_id' t).neg
    have hv := (decay_d (16*b) (-t)).comp t (hasDerivAt_id' t).neg
    have hh := (h.error _ ht' _ hu.2)
    have hn : |u t-x (-t)| ≤ 16*decay b (-t) := (decay_mul 16 b (-t)) ▸
      (show |u t-x (-t)| ≤ decay (16*b) (-t) from hu.2)
    have he : |-B (u t)-f (-t)* -1| < -decay (16*b) (-t)/4 * -1 := by
      rw [show -B (u t)-f (-t)* -1 = f (-t)-B (u t) by ring,decay_mul]
      linarith only [hh,hn,decay_pos hb (-t)]
    filter_upwards [Ioo_mem_nhdsGT ht.2,inside_right (hd.sub hd') hv hu.2 he] with s h₁ h₂
    exact ⟨⟨ht.1.trans h₁.1.le,h₁.2.le⟩,h₂⟩
  obtain ⟨u,hu,hv⟩ := confined hi (tube_compact hc hb) hr hx hs
  refine ⟨fun t => u (-t),hu,fun t ht => ?_⟩
  have ht' : -t ∈ Icc (-T) 0 := ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
  have hh : |u (-t)-x (- -t)| ≤ decay (16*b) (- -t) := (hv _ ht').1.2
  rw [neg_neg] at hh
  refine ⟨hh,?_⟩
  convert! (hv _ ht').2.comp t (hasDerivAt_id' t).neg using 1
  ring

end DH5.Track
end
