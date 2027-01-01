import ScaleTTPairHessian

/-! # Circular channels of the full gravitational Hessian -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open LatticeTT (freqSq freq)
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000


variable {S : Finset Site} {s c r : ℝ} (b : Frame)

def Frame.pairAmplitude (r : ℝ) (i : Site) : ℝ :=
  b.hbar * (Real.exp r * freqSq i.1.val / (4 * b.width i^2) - b.width i^2 / Real.exp r^3)

def Frame.oneEnergy (r : ℝ) (i : Site) : ℝ :=
  b.hbar * (Real.exp r * freqSq i.1.val / (4 * b.width i^2) + b.width i^2 / Real.exp r^3)

def sameAmplitude (r : ℝ) (i j : Mode S) : ℝ :=
  if i = j then b.oneEnergy r i.1.val else 0

def oppositeAmplitude (r : ℝ) (i j : Mode S) : ℝ :=
  if Bargmann.flip i = j then b.pairAmplitude r i.1.val else 0

theorem cross_channels (r : ℝ) (i j : Mode S) (z w : ℂ) :
    crossEnergy r (b.q (Pi.single i z)) (b.p (Pi.single i z))
      (b.q (Pi.single j w)) (b.p (Pi.single j w)) =
    2 * (sameAmplitude b r i j * (z.re * w.re + z.im * w.im) +
      oppositeAmplitude b r i j * (z.re * w.re - z.im * w.im)) := by
  rcases i with ⟨i,h⟩
  rcases j with ⟨j,k⟩
  rw [crossEnergy,Finset.sum_eq_single i]
  · rw [Fin.sum_univ_two]
    by_cases he : i = j
    · subst j
      cases h <;> cases k <;>
        simp [sameAmplitude,oppositeAmplitude,Bargmann.flip,Frame.q,Frame.p,
          Frame.pairAmplitude,Frame.oneEnergy,Frame.hbar] <;> ring
    · simp [sameAmplitude,oppositeAmplitude,Bargmann.flip,Frame.q,Frame.p,Pi.single_apply,he]
  · intro l _ hli
    simp [Frame.q,Frame.p,Pi.single_apply,hli]
  · exact fun he => (he (Finset.mem_univ _)).elim

theorem hessian_channels (u : LatticeChart.Chart S s c)
    (h : Inside s u.t ((r,0,0) : Input S)) (i j : Mode S) (z w : ℂ) :
    fderiv ℝ (fderiv ℝ (kernel b u)) (origin r)
      (0,Pi.single i z) (0,Pi.single j w) =
    (↑(2 * (sameAmplitude b r i j * (z.re * w.re + z.im * w.im) +
      oppositeAmplitude b r i j * (z.re * w.re - z.im * w.im))) : ℂ) := by
  rw [kernel_vertical_hessian b u h,cross_channels]

#print axioms cross_channels
#print axioms hessian_channels
end ADM.Quantum.ScaleTT
