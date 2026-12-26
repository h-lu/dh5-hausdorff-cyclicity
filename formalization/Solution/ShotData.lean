module

public import Solution.ShotTime

/-! ### Shooting from the upper right section and matching the lower endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Three

/-- The finite cuts are at signed reciprocal abscissas ±exp Z
and slopes ±N. -/
structure Cuts where
  Z : ℝ
  N : ℝ

namespace Law
variable (L : Law) (J : Cuts) (q : Param)

def across (z : ℝ) := L.roof.shoot 1 (q,-1,z)

def land (j z : ℝ) := (L.ramp j).shoot J.Z (q,z,L.ray j)

def leg (j s : ℝ) := (j/J.N) * L.regular.shoot (-j*J.N) (q,s,signed j J.Z)

def foot (j z : ℝ) := L.leg J q j (L.land J q j z)

def below (w : ℝ) := L.bottom.shoot (1/J.N) (q,-(1/J.N),w)

def enter (z : ℝ) := L.foot J q (-1) (L.across q z)

def gap (z : ℝ) := L.below J q (L.enter J q z) - L.foot J q 1 z

structure GoodLeg (j s : ℝ) : Prop where
  slopes : 0 < j*(s+j*J.N)
  good : L.regular.Good (-j*J.N) (q,s,signed j J.Z)

structure GoodSide (j z : ℝ) : Prop where
  clock : z < J.Z
  exists_path : (L.ramp j).Good J.Z (q,z,L.ray j)
  leg : L.GoodLeg J q j (L.land J q j z)

structure Good (z : ℝ) : Prop where
  h : 0 < L.h
  N : 0 < J.N
  roof : L.roof.Good 1 (q,-1,z)
  right : L.GoodSide J q 1 z
  left : L.GoodSide J q (-1) (L.across q z)
  bottom : L.bottom.Good (1/J.N) (q,-(1/J.N),L.enter J q z)

variable {L J q} {j s z : ℝ}

theorem GoodLeg.cont (h : L.GoodLeg J q j s) :
    ContinuousAt (fun p : Param × ℝ => L.leg J p.1 j p.2) (q,s) := by
  unfold leg
  apply continuousAt_const.mul
  exact h.good.cont.comp (x := (q,s)) (f := fun p : Param × ℝ => (p.1,p.2,signed j J.Z)) (by fun_prop)

theorem GoodSide.cont (h : L.GoodSide J q j z) :
    ContinuousAt (fun p : Param × ℝ => L.foot J p.1 j p.2) (q,z) := by
  have hc : ContinuousAt (fun p : Param × ℝ => L.land J p.1 j p.2) (q,z) :=
    h.exists_path.cont.comp (f := fun p : Param × ℝ => (p.1,p.2,L.ray j)) (by fun_prop)
  exact h.leg.cont.comp (f := fun p : Param × ℝ => (p.1,L.land J p.1 j p.2))
    (continuousAt_fst.prodMk hc)

theorem Good.cont (h : L.Good J q z) :
    ContinuousAt (fun p : Param × ℝ => L.gap J p.1 p.2) (q,z) := by
  have hc : ContinuousAt (fun p : Param × ℝ => L.across p.1 p.2) (q,z) :=
    h.roof.cont.comp (f := fun p : Param × ℝ => (p.1,-1,p.2)) (by fun_prop)
  have hh : ContinuousAt (fun p : Param × ℝ => L.enter J p.1 p.2) (q,z) :=
    h.left.cont.comp (x := (q,z)) (g := fun p : Param × ℝ => L.foot J p.1 (-1) p.2) (f := fun p : Param × ℝ => (p.1,L.across p.1 p.2))
      (continuousAt_fst.prodMk hc)
  have hb : ContinuousAt (fun p : Param × ℝ => L.below J p.1 (L.enter J p.1 p.2)) (q,z) :=
    h.bottom.cont.comp (f := fun p : Param × ℝ => (p.1,-(1/J.N),L.enter J p.1 p.2))
      (continuousAt_fst.prodMk (continuousAt_const.prodMk hh))
  exact hb.sub h.right.cont

end Law

end DH5.Three
end
