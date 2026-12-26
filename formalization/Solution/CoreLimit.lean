module

public import Solution.CoreSeries

/-! ### Moving central sections and the limiting graph equation -/

@[expose] public section
noncomputable section
open Set Filter Topology Function I41
namespace DH5.Line.Core.Series

variable {p : ℕ → Params} {Γ : ℕ → Orbit} {c : ℕ → ℝ} {l : Ultrafilter ℕ}
    {b a H : ℝ} {z k : ℝ → ℝ} (e : Series l p c Γ b a H z k)
include e

section
variable {ι : Type} {u : Ultrafilter ι} {n : ι → ℕ} {t : ι → ℝ} {r : ℝ}

theorem Z (hn : Tendsto n u l) (ht : Tendsto t u (𝓝 r)) :
    Tendsto (fun j => curve p c Γ (n j) (t j)) u (𝓝 (z r)) := by
  have he := hn.mono_right e.le
  obtain ⟨s,hs⟩ := e.seq.slope_limit he ht
  have h₁ := ((e.lz r).comp hn).add (((e.lk r).comp hn).mul (ht.sub_const r))
  have h₂ := ((e.lz r).comp hn).sub (hs.mul (ht.const_sub r))
  rw [sub_self,mul_zero,add_zero] at h₁
  rw [sub_self,mul_zero,sub_zero] at h₂
  have hh := (hn.eventually (e.core r)).and (e.seq.control he ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (hh.mono fun _ hi => hi.1.tangent hi.2.1)
    (hh.mono fun _ hi => le_sub_iff_add_le.mpr (hi.2.1.tangent hi.1))

theorem speed (hn : Tendsto n u l) (ht : Tendsto t u (𝓝 r)) :
    Tendsto (fun j => vel p c Γ (n j) (t j)) u (𝓝 (a-b*r+z r)) := by
  have he := hn.mono_right e.le
  have hz := e.Z hn ht
  have h₁ := (((e.seq.lim.quad.comp he).mul (ht.pow 2)).sub ((e.lb.comp hn).mul ht)).add
    (e.la.comp hn)
  have h₂ := ((e.seq.lim.normal.comp he).add ((e.seq.Bsmall.comp he).mul ht)).add
    ((e.seq.Csmall.comp he).mul hz)
  convert h₁.add (hz.mul h₂) using 2
  congr 1; ring

theorem divg (hn : Tendsto n u l) (ht : Tendsto t u (𝓝 r)) :
    Tendsto (fun j => Dv (cfg p c (n j)) (t j) (curve p c Γ (n j) (t j))) u (𝓝 (r-b)) := by
  have he := hn.mono_right e.le
  convert (((((e.seq.lim.quad.comp he).const_mul 2).mul ht).sub (e.lb.comp hn)).add
    ((e.seq.Bsmall.comp he).mul (e.Z hn ht))).add ht using 2
  congr 1; ring

theorem vertical (hn : Tendsto n u l) (ht : Tendsto t u (𝓝 r)) :
    Tendsto (fun j => Vz (cfg p c (n j)) (t j) (curve p c Γ (n j) (t j))) u (𝓝 1) := by
  have he := hn.mono_right e.le
  simpa only [zero_mul,mul_zero,add_zero] using!
    ((e.seq.lim.normal.comp he).add ((e.seq.Bsmall.comp he).mul ht)).add
      (((e.seq.Csmall.comp he).const_mul 2).mul (e.Z hn ht))

end

theorem speed_at (t : ℝ) : Tendsto (fun i => vel p c Γ i t) l (𝓝 (a-b*t+z t)) :=
  e.speed tendsto_id tendsto_const_nhds

theorem drift (t : ℝ) : 0 ≤ a-b*t+z t :=
  ge_of_tendsto (e.speed_at t) ((e.core t).mono fun _ hi => hi.speed.le)

theorem identity (t : ℝ) : k t*(a-b*t+z t) = t*z t+H := by
  apply tendsto_nhds_unique_of_eventuallyEq ((e.lk t).mul (e.speed_at t))
    (((e.lz t).const_mul t).add e.lH)
  filter_upwards [e.core t] with i hi
  exact div_mul_cancel₀ _ hi.speed.ne'

theorem inbound : 0 ≤ b := by
  have he : Tendsto (fun x : ℝ => a/x + b + 1/x) atTop (𝓝 b) := by
    simpa using ((tendsto_const_nhds (x := a)).div_atTop tendsto_id |>.add_const b).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  apply ge_of_tendsto he
  filter_upwards [eventually_ge_atTop 1000000] with K hK
  have hp : 0 < K := by linarith only [hK]
  have hy := e.input K hK
  have hH := (le_max_of_le_right (le_max_right |a| |H|)).trans_eq e.full
  have hz : z (-K) ≤ 1 := by
    apply hy.trans
    rw [div_le_iff₀ hp]
    linarith only [hK,hH]
  field_simp
  linarith only [e.drift (-K),hz]

end DH5.Line.Core.Series
end
