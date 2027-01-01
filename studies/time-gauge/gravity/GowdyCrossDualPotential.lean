import GowdyCrossDualBase

/-! # A C² dual potential from the polarized constraint integrals

On the universal cover the spatial coordinate X(T,x)=x is itself
a wave solution. Polarizing the two constraint currents against X
gives T fₓ and T fₜ. This supplies a jointly C² primitive directly
from the established reconstruction theorem. Its value at one
point identifies it with the specified integral formula. -/

noncomputable section
namespace ADM.Gowdy.Cross
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 760000

variable {f ψ χ : Field} {s t : ℝ}

theorem Dual.time_difference (h : Dual f ψ) (hf : Smooth2 f) (hψ : Regular ψ)
    (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ u in s..t, u * dx f (u,x)) = ψ (t,x) - ψ (s,x) := by
  have hc : ContinuousOn (fun p => p.1 * dx f p) halfPlane :=
    continuous_fst.continuousOn.mul hf.first_x.cont
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => ψ (u,x))
    (fun u hu => ?_) (time_integrable hc hs ht x)
  have hp := time_pos hs ht hu
  simpa only [h.t (u,x) hp] using hψ.t (u,x) hp

theorem Dual.space_difference (h : Dual f ψ) (hf : Smooth2 f) (hψ : Regular ψ)
    (ht : 0 < t) (a b : ℝ) :
    (∫ x in a..b, t * dt f (t,x)) = ψ (t,b) - ψ (t,a) := by
  have hc : Continuous (fun x => t * dt f (t,x)) :=
    continuous_const.mul (space_cont hf.first_t.cont ht)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => ψ (t,x))
    (fun x _ => ?_) (hc.intervalIntegrable _ _)
  simpa only [h.x (t,x) ht] using hψ.x (t,x) ht

theorem Dual.eq_dual (h : Dual f ψ) (hf : Smooth2 f) (hψ : Regular ψ)
    (hs : 0 < s) (p : ℝ × ℝ) (hp : 0 < p.1) :
    ψ p = dual f s (ψ (s,0)) p := by
  rw [dual,h.time_difference hf hψ hs hp,h.space_difference hf hψ hs]
  simp only [Prod.mk.eta]
  ring

theorem Dual.unique (h : Dual f ψ) (k : Dual f χ) (hf : Smooth2 f)
    (hψ : Regular ψ) (hχ : Regular χ) (hs : 0 < s)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    ψ p - χ p = ψ (s,0) - χ (s,0) := by
  rw [h.eq_dual hf hψ hs p hp,k.eq_dual hf hχ hs p hp,dual,dual]
  ring

private def X : Field := fun p => p.2

private theorem X_smooth : Smooth2 X := contDiff_snd.contDiffOn

private theorem X_t (p : ℝ × ℝ) : dt X p = 0 := (hasDerivAt_const p.1 p.2).deriv

private theorem X_x (p : ℝ × ℝ) : dx X p = 1 := (hasDerivAt_id' p.2).deriv

private theorem X_solves : Solves X := by
  intro p hp
  rw [wave,dt_congr (g := fun _ => 0) (fun q _ => X_t q) p hp,
    dx_congr (g := fun _ => 1) (fun q _ => X_x q) p hp,X_t]
  simp [dt,dx]

private theorem polar (hf : Smooth2 f) (p : ℝ × ℝ) (hp : 0 < p.1) :
    energy f p + energy X p - energy (f-X) p = p.1 * dx f p ∧
    flux f p + flux X p - flux (f-X) p = p.1 * dt f p := by
  have et : dt (f-X) p = dt f p - dt X p :=
    ((hf.regular.t p hp).sub (X_smooth.regular.t p hp)).deriv
  have ex : dx (f-X) p = dx f p - dx X p :=
    ((hf.regular.x p hp).sub (X_smooth.regular.x p hp)).deriv
  simp only [energy,flux,et,ex,X_t,X_x]
  constructor <;> ring

private theorem primitive (hf : Smooth2 f) (hw : Solves f) (hs : 0 < s) (c : ℝ) :
    ∃ ψ : Field, Smooth2 ψ ∧ Dual f ψ ∧ ψ (s,0) = c := by
  have hx := reconstruct_potential X_smooth X_solves hs 0
  have h := reconstruct_potential hf hw hs c
  have hy : Smooth2 (f-X) := ContDiffOn.sub hf X_smooth
  have k := reconstruct_potential hy (hw.sub X_solves hf.regular X_smooth.regular) hs 0
  refine ⟨reconstruct f c s + reconstruct X 0 s - reconstruct (f-X) 0 s,
    ContDiffOn.sub (ContDiffOn.add (h.smooth hf) (hx.smooth X_smooth)) (k.smooth hy),
    ⟨?_,?_⟩,?_⟩
  · intro p hp
    exact (((h.t p hp).add (hx.t p hp)).sub (k.t p hp)).deriv.trans (polar hf p hp).1
  · intro p hp
    exact (((h.x p hp).add (hx.x p hp)).sub (k.x p hp)).deriv.trans (polar hf p hp).2
  simp [reconstruct_base]

private theorem realize (hf : Smooth2 f) (hw : Solves f) (hs : 0 < s) (c : ℝ) :
    Smooth2 (dual f s c) ∧ Dual f (dual f s c) := by
  obtain ⟨ψ,hψ,h,hc⟩ := primitive hf hw hs c
  have he (p : ℝ × ℝ) (hp : 0 < p.1) : dual f s c p = ψ p := by
    rw [← hc]
    exact (h.eq_dual hf hψ.regular hs p hp).symm
  exact ⟨ContDiffOn.congr hψ (fun p hp => he p hp),
    fun p hp => (dt_congr he p hp).trans (h.t p hp),
    fun p hp => (dx_congr he p hp).trans (h.x p hp)⟩

theorem dual_smooth (hf : Smooth2 f) (hw : Solves f) (hs : 0 < s) (c : ℝ) :
    Smooth2 (dual f s c) := (realize hf hw hs c).1

theorem dual_dual (hf : Smooth2 f) (hw : Solves f) (hs : 0 < s) (c : ℝ) :
    Dual f (dual f s c) := (realize hf hw hs c).2

#print axioms Dual.time_difference
#print axioms Dual.space_difference
#print axioms Dual.eq_dual
#print axioms Dual.unique
#print axioms dual_smooth
#print axioms dual_dual

end ADM.Gowdy.Cross
