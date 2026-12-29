import GowdyGeometryEnergy

/-!
# Cauchy uniqueness of periodic C² waves on t > 0

The result applies directly to arbitrary periodic fields. It does not
assume a Fourier series, a finite spectral cutoff or a chosen mode basis.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 680000

variable {φ ψ : Field} {s t : ℝ}

theorem Solves.sub (h : Solves φ) (k : Solves ψ) (hφ : Regular φ) (hψ : Regular ψ) :
    Solves (φ - ψ) := by
  intro p hp
  have ht (q : ℝ × ℝ) (hq : 0 < q.1) : dt (φ - ψ) q = (dt φ - dt ψ) q :=
    ((hφ.t q hq).sub (hψ.t q hq)).deriv
  have hx (q : ℝ × ℝ) (hq : 0 < q.1) : dx (φ - ψ) q = (dx φ - dx ψ) q :=
    ((hφ.x q hq).sub (hψ.x q hq)).deriv
  have htt : dt (dt φ - dt ψ) p = dt (dt φ) p - dt (dt ψ) p :=
    ((hφ.tt p hp).sub (hψ.tt p hp)).deriv
  have hxx : dx (dx φ - dx ψ) p = dx (dx φ) p - dx (dx ψ) p :=
    ((hφ.xx p hp).sub (hψ.xx p hp)).deriv
  rw [wave, dt_congr ht p hp, dx_congr hx p hp, ht p hp, Pi.sub_apply, htt, hxx]
  have e := h p hp
  have d := k p hp
  unfold wave at e d
  linear_combination e - d

theorem cauchy_unique (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (h : Solves φ) (k : Solves ψ)
    (hf : Periodic φ) (hg : Periodic ψ) (hs : 0 < s)
    (h0 : ∀ x : ℝ, φ (s,x) = ψ (s,x)) (h1 : ∀ x : ℝ, dt φ (s,x) = dt ψ (s,x))
    (ht : 0 < t) (x : ℝ) : φ (t,x) = ψ (t,x) := by
  have hz : Smooth2 (φ - ψ) := ContDiffOn.sub hφ hψ
  have hw := h.sub k hφ.regular hψ.regular
  have hp : Periodic (φ - ψ) := by
    intro u hu y
    simp only [Pi.sub_apply, hf u hu y, hg u hu y]
  have he (y : ℝ) : energy (φ - ψ) (s,y) = 0 := by
    have d : dt (φ - ψ) (s,y) = dt φ (s,y) - dt ψ (s,y) :=
      ((hφ.regular.t (s,y) hs).sub (hψ.regular.t (s,y) hs)).deriv
    have ex : (fun z => (φ - ψ) (s,z)) = fun _ => (0 : ℝ) :=
      funext fun z => sub_eq_zero.mpr (h0 z)
    have e : dx (φ - ψ) (s,y) = 0 := by
      simp only [dx]
      rw [ex]
      exact (hasDerivAt_const y (0:ℝ)).deriv
    simp [energy, d, h1 y, e]
  have hd (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt (fun v => (φ - ψ) (v,x)) 0 u := by
    have hpos := time_pos hs ht hu
    have e := hz.regular.t (u,x) hpos
    rw [(derivatives_zero hz hw hp hs he hpos x).1] at e
    exact e
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => (φ - ψ) (v,x))
    (f' := fun _ => (0 : ℝ)) hd intervalIntegrable_const
  simpa [h0 x, sub_eq_zero] using e.symm

#print axioms Solves.sub
#print axioms cauchy_unique

end ADM.Gowdy
