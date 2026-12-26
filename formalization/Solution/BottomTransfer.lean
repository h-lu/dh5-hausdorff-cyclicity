module

public import Solution.BottomInward
public import Solution.Canonical

/-! ### A common domain of initial values for the lower transfer -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Bottom

def inputs := Ioo (1-a-a^2/16) (1-a+a^2/16)

def valid (p : Params) := {z : Point | 0 < z.2 ∧ 0 < speed p z.1 z.2}

def T (p : Params) := Scalar.transfer (F p) (-a) a

theorem ordered : -a ≤ a := neg_le_self a_pos.le

theorem interval : uIcc (-a) a = Icc (-a) a := uIcc_of_le ordered

variable {p : Params} {x t w : ℝ} {C : Orbit}

theorem valid_open (p : Params) : IsOpen (valid p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hc : ContinuousAt (fun q : Point => speed p q.1 q.2) z := by
    have hn := hz.1.ne'
    unfold speed g
    fun_prop
  exact ((continuous_snd.tendsto z).eventually_const_lt hz.1).and
    (hc.tendsto.eventually_const_lt hz.2)

theorem valid_smooth (p : Params) :
    ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (F p)) (valid p) :=
  (valid_open p).contDiffOn_iff.mpr (fun _ hz => F_smooth hz.1 hz.2)

theorem start (hp : Gate p) (hx : x ∈ inputs) :
    Box p (-a) x ∧ a^2/2 ≤ speed p (-a) x := by
  have hs := hp.bound
  have hg := (abs_le.mp (g_le p (t := -a) (by norm_num [a]))).2.trans hs
  have hf := abs_le.mp ((f_bound p (t := -a) (by norm_num [a]) x).trans hs)
  have hx' : 3/4 < x := by norm_num [inputs,a] at hx; linarith only [hx.1]
  have hd : g p (-a)/x ≤ a^2/3 := by
    rw [div_le_iff₀ (by linarith only [hx'])]
    norm_num [a] at hg ⊢
    linarith only [hx',hg]
  have hb : a^2*2/3 ≤ speed p (-a) x := by
    rw [speed,neg_sq]
    linarith only [hd,sq_nonneg p.ε]
  norm_num [inputs,a] at hx hf hb ⊢
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩ <;> linarith only [hx.1,hx.2,hf.1,hf.2,hb]

structure Crossing (p : Params) (x : ℝ) (φ : Scalar.Eqn) : Prop
    extends Scalar.Passage (F p) (-a) a x φ where
  box : ∀ t ∈ uIcc (-a) a, Box p t (φ t x)
  germ : T p =ᶠ[𝓝 x] φ a

theorem crossing (hp : Gate p) (hx : x ∈ inputs) :
    ∃ φ, Crossing p x φ := by
  obtain ⟨u,hu,hs⟩ := Scalar.confined ordered (region_compact p) (nice hp)
    ⟨left_mem_Icc.mpr ordered,(start hp hx).1⟩ (step hp)
  have htr : Scalar.Trace (valid p) (F p) (min (-a) a) (max (-a) a) u := by
    rw [min_eq_left ordered,max_eq_right ordered]
    intro t ht
    have hb : Box p t (u t) := (hs t ht).1.2
    exact ⟨⟨hb.pos,hb.speed hp ht⟩,(hs t ht).2⟩
  obtain ⟨φ,hφ,he,hg⟩ := htr.germ (valid_open p) (valid_smooth p)
  rw [← hu]
  refine ⟨φ,hφ,fun t ht => ?_,hg⟩
  rw [he t ht]
  exact (hs t (interval ▸ ht)).1.2

theorem marked_T (hc : marked (normalField p) 0 C) :
    T p (W C (-a)) = W C a := by
  have h : Scalar.Path (F p) (-a) a (W C (-a)) (W C) :=
    ⟨rfl,fun t _ => ⟨(F_smooth (z := (t,W C t)) (pos hc.2 _) (speed_pos hc t)).of_le
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top)),deriv hc t⟩⟩
  exact h.end_eq

theorem limit_input {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    a * Chart.leftShape r a⁻¹ ∈ inputs := by
  have hs : a * Chart.leftShape r a⁻¹ = 1-a+a*((1-r)*Real.exp (r-64)) := by
    norm_num [Chart.leftShape,a,show ¬ (64:ℝ) ≤ r by linarith only [hr.2]]
    ring
  have he : Real.exp (r-64) < 1/1024 := by
    rw [← neg_sub,Real.exp_neg,inv_lt_comm₀ (by positivity) (by norm_num)]
    have h : 32 < Real.exp ((64-r)/2) := by
      linarith only [Real.add_one_le_exp ((64-r)/2),hr.2]
    rw [show 64-r = (64-r)/2+(64-r)/2 by ring,Real.exp_add]
    linarith only [mul_self_lt_mul_self (by norm_num) h]
  have hn := mul_nonneg (sub_nonneg.mpr hr.2) (Real.exp_pos (r-64)).le
  have hb := mul_le_of_le_one_left (Real.exp_pos (r-64)).le
    (by linarith only [hr.1] : 1-r ≤ 1)
  rw [hs]
  norm_num [a,inputs]
  constructor <;> linarith only [he,hb,hn]

end DH5.Bottom
end
