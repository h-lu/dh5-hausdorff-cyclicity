module

public import Solution.WindowAngle

/-! ### Reading the signed angle from the line equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

structure Sample (X : Phys) (P : Model) (B : Axes) (w U V : ℝ*) (q : ℝ) : Prop
    extends Adapted (X.rot U V) P B w q where
  base : X.Close
  cos : Lim U 1
  sin : Lim V 0
  circle : U^2+V^2 = 1

namespace Sample
open Adapted
variable {X : Phys} {P : Model} {B : Axes} {w U V r d : ℝ*} {q : ℝ}
    (e : Sample X P B w U V q)
include e

theorem invariant (hr : Lim r (1-q)) (hg : Tiny d (P.G r)) (hl : Tiny d (P.L r)) :
    Tiny d (X.C.ev (z P B r)) := by
  have h := e.cubic_error hr hg hl
  rwa [Cub.ev,X.rotate_hom _ _ U V e.circle] at h

theorem read (hr : Lim r (1-q)) (hg : Tiny d (P.G r)) (hl : Tiny d (P.L r)) :
    Tiny d (V/U-X.tan (z P B r)) := by
  let s := z P B r
  have hs : Lim s 0 := e.horiz hr
  have h₁ := e.line_error hr hg hl Lim.zero.bdd Lim.one.bdd
  have h₂ := e.line_error hr hg hl Lim.one.bdd Lim.one.bdd
  rw [X.rotate_cross _ _ U V _ e.circle,X.rotate_lin _ _ U V _ e.circle,mul_zero,
    sub_zero,mul_one] at h₁
  rw [X.rotate_cross _ _ U V _ e.circle,X.rotate_lin _ _ U V _ e.circle,mul_one] at h₂
  change Tiny d (X.y₀ s-X.det*n P B r 0 1) at h₁
  change Tiny d (X.y₁ s-X.det*(1-s)*n P B r 1 1) at h₂
  have ha : Lim ((X.rot U V).lin 1 s) 1 := (e.phys.at_z hs).1
  have hb := (e.phys.at_z hs).2.1
  have hc := (h₂.mul ha.bdd).add ((h₁.mul (Lim.one.sub hs).bdd).mul
    (hb.sub ha).bdd)
  have he : Tiny d (U*X.A s+V*X.B s) := by
    convert hc using 1
    have hh := e.null hr
    change n P B r ((X.rot U V).lin 1 s) ((X.rot U V).aux 1 s) = 0 at hh
    rw [linear] at hh
    rw [linear r 1 1]
    dsimp [Phys.A,Phys.B,Phys.m,Phys.n,Phys.rot,Phys.lin,Phys.aux] at hh ⊢
    linear_combination X.det*(1-s)*hh
  have ht := (e.base.ang hs).2
  have hu := e.cos.ne one_ne_zero
  have hv := ht.ne one_ne_zero
  rw [Phys.tan,div_sub_div _ _ hu hv,show V*X.B s-U*(-X.A s) = U*X.A s+V*X.B s by ring]
  exact he.div (e.cos.mul ht) (by norm_num)
end Sample

end DH5.Window
end
