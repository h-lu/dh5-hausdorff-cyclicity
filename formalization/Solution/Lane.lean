module

public import Solution.PlaneTransfer
public import Solution.SkyReturn

/-! ### Logarithmic distance and scaled height on either side of the line -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Lane

structure Data where
  p : ℝ
  d : ℝ
  j : ℝ
  h : ℝ
  f : ℝ
  B : ℝ
  C : ℝ

def coeff (p : Params) (c σ : ℝ) : Data :=
  ⟨A p c,σ*d p c,j p c,-σ*h p c,f p c,σ*B p c,C p c⟩

def v (r : ℝ) := Real.exp (-r)
def m (r : ℝ) := (1+v r)⁻¹
def l (r : ℝ) := 2-m r
def ρ (r : ℝ) := Real.exp r*m r
def dm (r : ℝ) := m r*(1-m r)
def ddm (r : ℝ) := dm r*(1-2*m r)

def P (q : Data) (r : ℝ) := q.p+q.d*v r+q.j*v r^2
def P₁ (q : Data) (r : ℝ) := -(q.d*v r)-2*q.j*v r^2
def P₂ (q : Data) (r : ℝ) := q.d*v r+4*q.j*v r^2
def Q (q : Data) (r : ℝ) := q.f+(q.B-q.f)*m r
def Q₁ (q : Data) (r : ℝ) := (q.B-q.f)*dm r
def Q₂ (q : Data) (r : ℝ) := (q.B-q.f)*ddm r
def R (q : Data) (r : ℝ) := q.C*m r^2
def R₁ (q : Data) (r : ℝ) := 2*q.C*m r*dm r
def R₂ (q : Data) (r : ℝ) := 2*q.C*(dm r^2+m r*ddm r)
def H (q : Data) (r : ℝ) := q.h*v r^2*(1+v r)
def H₁ (q : Data) (r : ℝ) := -q.h*v r^2*(2+3*v r)

def V (q : Data) (r w : ℝ) := P q r+Q q r*w+R q r*w^2
def Vr (q : Data) (r w : ℝ) := P₁ q r+Q₁ q r*w+R₁ q r*w^2
def Vw (q : Data) (r w : ℝ) := Q q r+2*R q r*w
def Vrr (q : Data) (r w : ℝ) := P₂ q r+Q₂ q r*w+R₂ q r*w^2
def Vrw (q : Data) (r w : ℝ) := Q₁ q r+2*R₁ q r*w
def W (q : Data) (r w : ℝ) := -w+l r*V q r w*w+H q r
def Wr (q : Data) (r w : ℝ) :=
  (-dm r*V q r w+l r*Vr q r w)*w+H₁ q r
def Ww (q : Data) (r w : ℝ) := -1+l r*(V q r w+Vw q r w*w)
def Tr (q : Data) (r w : ℝ) := -Vrr q r w-dm r*(V q r w+Vw q r w*w)+
    l r*(Vr q r w+Vrw q r w*w)
def Tw (q : Data) (r w : ℝ) := -Vrw q r w+l r*(2*Vw q r w+2*R q r*w)
def law (q : Data) : Plane.Law :=
  ⟨fun r w => -V q r w, W q,fun r w => -Vr q r w,fun r w => -Vw q r w,
    Wr q,Ww q,Tr q,Tw q⟩

theorem vp (r : ℝ) : 0 < v r := Real.exp_pos _
theorem mp (r : ℝ) : 0 < m r := inv_pos.mpr (add_pos one_pos (vp _))
theorem ml (r : ℝ) : m r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (vp _).le)
theorem lp (r : ℝ) : 1 ≤ l r := by unfold l; linarith only [ml r]
theorem ll (r : ℝ) : l r ≤ 2 := sub_le_self _ (mp r).le
theorem ρp (r : ℝ) : 0 < ρ r := mul_pos (Real.exp_pos _) (mp _)
theorem small_m (r : ℝ) : 1-m r = v r*m r := by
  have := vp r; unfold m; field_simp; ring

theorem v_d (r : ℝ) : HasDerivAt v (-v r) r := by
  simpa [v] using! (hasDerivAt_id' r).neg.exp
theorem m_d (r : ℝ) : HasDerivAt m (dm r) r := by
  have hp := add_pos one_pos (vp r)
  convert! ((v_d r).const_add 1).inv hp.ne' using 1
  rw [dm,small_m,m]
  field_simp
theorem dm_d (r : ℝ) : HasDerivAt dm (ddm r) r := by
  convert! (m_d r).mul ((m_d r).const_sub 1) using 1
  unfold ddm; ring
theorem l_d (r : ℝ) : HasDerivAt l (-dm r) r := (m_d r).const_sub _
theorem ρ_d (r : ℝ) : HasDerivAt ρ (l r*ρ r) r := by
  convert! (Real.hasDerivAt_exp r).mul (m_d r) using 1
  unfold dm l ρ; ring

theorem m_smooth : ContDiff ℝ (⊤ : ℕ∞) m :=
  (show ContDiff ℝ (⊤ : ℕ∞) (fun r => 1+v r) by unfold v; fun_prop).inv
    (fun r => (add_pos one_pos (vp r)).ne')

end DH5.Line.Lane
end
