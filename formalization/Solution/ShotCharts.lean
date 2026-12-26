module

public import Solution.ShotMotion

/-! ### Four scalar charts for one traversal in the stretched coordinates -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

open Scalar

def signed (j z : ℝ) := j * Real.exp z
def sidePoint (ε σ u : ℝ) := point ε 1 σ u
def lowPoint (ε t w : ℝ) := point ε t (-1) w

namespace Law

variable (L : Law)

def ray (j : ℝ) := 3/4+j*(1/4+L.h)
def height (t : ℝ) := 1/4+L.h-3/4*t

def topPoint (ε t z : ℝ) := point ε (-t) (L.height t) (Real.exp z)

def high (q : Param) (t z : ℝ) := L.cross q (-t) (L.height t) (Real.exp z)
def rise (q : Param) (t z : ℝ) :=
  L.V q (-t) (L.height t) (Real.exp z) - 3/4 * L.U q (-t) (L.height t) (Real.exp z)

def roof : System Param where
  rhs q t z := -L.rise q t z / L.high q t z
  domain := {p | 0 < L.high p.1 p.2.1 p.2.2}
  opened := isOpen_lt continuous_const (by unfold high height cross D P Q A B H; fun_prop)
  smooth := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.div
    · dsimp [rise,U,V,P,Q,A,B,H,height]; fun_prop
    · dsimp [high,cross,D,P,Q,A,B,H,height]; fun_prop
    exact (show 0 < L.high z.1 z.2.1 z.2.2 from hz).ne'

def ramp (j : ℝ) : System Param where
  rhs q z s := -L.cross q 1 s (signed j z) / L.U q 1 s (signed j z)
  domain := {p | 0 < L.U p.1 1 p.2.2 (signed j p.2.1)}
  opened := isOpen_lt continuous_const (by unfold signed U P A B H; fun_prop)
  smooth := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.div
    · dsimp [cross,D,P,Q,A,B,H,signed]; fun_prop
    · dsimp [U,P,A,B,H,signed]; fun_prop
    exact (show 0 < L.U z.1 1 z.2.2 (signed j z.2.1) from hz).ne'

def regular : System Param where
  rhs q s u := -(u*L.U q 1 s u)/L.cross q 1 s u
  domain := {p | 0 < p.2.2 * L.cross p.1 1 p.2.1 p.2.2}
  opened := isOpen_lt continuous_const (by unfold cross D P Q A B H; fun_prop)
  smooth := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.div
    · dsimp [U,P,A,B,H]; fun_prop
    · dsimp [cross,D,P,Q,A,B,H]; fun_prop
    exact right_ne_zero_of_mul (show 0 < z.2.2*L.cross z.1 1 z.2.1 z.2.2 from hz).ne'

def bottom : System Param where
  rhs q t w := w*L.V q t (-1) w/L.cross q t (-1) w
  domain := {p | 0 < p.2.2 ∧ 0 < L.cross p.1 p.2.1 (-1) p.2.2}
  opened := by
    exact (show IsOpen {p : Data Param | 0 < p.2.2} from
      isOpen_lt continuous_const continuous_snd.snd).inter
      (show IsOpen {p : Data Param | 0 < L.cross p.1 p.2.1 (-1) p.2.2} from
        isOpen_lt continuous_const (by unfold cross D P Q A B H; fun_prop))
  smooth := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.div
    · dsimp [V,Q,A,B,H]; fun_prop
    · dsimp [cross,D,P,Q,A,B,H]; fun_prop
    exact (show 0 < L.cross z.1 z.2.1 (-1) z.2.2 from hz.2).ne'

theorem top_start (ε z : ℝ) :
    L.topPoint ε (-1) z = sidePoint ε (L.ray 1) (signed 1 z) := by
  simp [topPoint,sidePoint,height,ray,signed]; ring_nf

theorem top_finish (ε z : ℝ) :
    L.topPoint ε 1 z = sidePoint ε (L.ray (-1)) (signed (-1) z) := by
  ext <;> simp [topPoint,sidePoint,point,height,ray,signed] <;> ring

end Law

end DH5.Three
end
