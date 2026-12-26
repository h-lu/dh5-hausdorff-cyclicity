module

public import Solution.WindowAgree

/-! ### An angle determined by a slope in the original axes -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Window

namespace Phys
variable (X : Phys) (z : ℝ*)

def y₀ := X.cross z (X.first 0 1) (X.second 0 1)
def y₁ := X.cross z (X.first 1 1) (X.second 1 1)
def m := X.y₁ z-(1-z)*X.y₀ z
def n := (1-z)*X.y₀ z
def A := X.m z*X.lin 1 z+X.n z*X.aux 1 z
def B := X.n z*X.lin 1 z-X.m z*X.aux 1 z
def tan := -X.A z/X.B z

variable {X z} {t d : ℝ*}

theorem Close.at_z (h : X.Close) (hz : Lim z 0) :
    Lim (X.lin 1 z) 1 ∧ Lim (X.aux 1 z) 0 ∧ Lim (X.m z) 0 ∧ Lim (X.n z) 1 := by
  have h₁ : Lim (X.lin 1 z) 1 := by
    simpa [lin] using (h.a.mul Lim.one).add (h.b.mul hz)
  have h₂ : Lim (X.aux 1 z) 0 := by
    simpa [aux] using (h.c.mul Lim.one).add (h.d.mul hz)
  have ha : Lim (X.y₀ z) 1 := by
    simpa [y₀,cross,first,second] using (h₁.mul h.u).sub (h₂.mul h.r)
  have hb : Lim (X.y₁ z) 1 := by
    simpa [y₁,cross,first,second] using (h₁.mul ((h.s.add h.t).add h.u)).sub
      (h₂.mul ((h.p.add h.q).add h.r))
  have hc : Lim (X.n z) 1 := by simpa [n] using (Lim.one.sub hz).mul ha
  exact ⟨h₁,h₂,by simpa only [sub_self] using! hb.sub hc,hc⟩

theorem Close.ang (h : X.Close) (hz : Lim z 0) : Lim (X.A z) 0 ∧ Lim (X.B z) 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := h.at_z hz
  exact ⟨by simpa using! (hc.mul ha).add (hd.mul hb),
         by simpa using! (hd.mul ha).sub (hc.mul hb)⟩

theorem Close.compare (h : X.Close) (hz : Lim z 0) (ht : Lim t 0)
    (hd : Tiny d (z-t)) : Tiny d (X.tan z-X.tan t) := by
  have he : Agree d z t := ⟨hz.bdd,ht.bdd,hd⟩
  have ha := ((Agree.same d h.a.bdd).mul (Agree.num d 1)).add ((Agree.same d h.b.bdd).mul he)
  have hb := ((Agree.same d h.c.bdd).mul (Agree.num d 1)).add ((Agree.same d h.d.bdd).mul he)
  have hu : Agree d (X.y₀ z) (X.y₀ t) := by
    simpa [y₀,cross,first,second,lin,aux] using! (ha.mul (Agree.same d h.u.bdd)).sub
      (hb.mul (Agree.same d h.r.bdd))
  have hv : Agree d (X.y₁ z) (X.y₁ t) := by
    simpa [y₁,cross,first,second,lin,aux] using! (ha.mul (Agree.same d ((h.s.add h.t).add h.u).bdd)).sub
      (hb.mul (Agree.same d ((h.p.add h.q).add h.r).bdd))
  have hn : Agree d (X.n z) (X.n t) := ((Agree.num d 1).sub he).mul hu
  have hm := hv.sub hn
  have hA : Agree d (X.A z) (X.A t) := (hm.mul ha).add (hn.mul hb)
  have hB : Agree d (X.B z) (X.B t) := (hn.mul ha).sub (hm.mul hb)
  exact (hA.neg.div hB (h.ang hz).2 (h.ang ht).2 one_ne_zero one_ne_zero).subtr
end Phys

end DH5.Window
end
