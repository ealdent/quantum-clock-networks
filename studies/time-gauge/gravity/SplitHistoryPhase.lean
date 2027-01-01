import SplitTimeFrame
import SplitCapBase

/-! # Eigenvectors evolve by a clock phase -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {U : ℝ → Slice.Pair.Op H}

/-- Orbit with the physical Schrödinger sign, for all input vectors. -/
structure Dynamics (A : H →L[ℂ] H) (U : ℝ → Slice.Pair.Op H) : Prop where
  law : Slice.GroupLaw U
  derivative : ∀ x, HasDerivAt (fun t => U t x) (-Complex.I • A x) 0

theorem phase_eq (e t : ℝ) : phase e t = Recovery.phase e t := by
  unfold phase Recovery.phase
  congr 1
  ring

theorem Dynamics.eigen_phase (hu : Dynamics A U) {x : H} {e : ℝ}
    (hx : A x = (e:ℂ) • x) (t : ℝ) : U t x = phase e t • x := by
  let g := fun s => Recovery.phase (-e) s • U s x
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    refine ((Recovery.phase_deriv (-e) s).smul
      (hu.law.at_time (hu.derivative x) s)).congr_deriv ?_
    simp only [hx,map_smul,Complex.ofReal_neg,neg_neg,smul_smul,←add_smul]
    rw [show Recovery.phase (-e) s * (-Complex.I * (e:ℂ)) +
      Recovery.phase (-e) s * ((e:ℂ) * Complex.I) = 0 by ring,zero_smul]

  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hz : g 0 = x := by simp [g,Recovery.phase,hu.law.zero]
  rw [hz] at hc
  have h1 : phase e t * Recovery.phase (-e) t = 1 := by
    rw [phase_eq,Recovery.phase,Recovery.phase,←Complex.exp_add,Complex.ofReal_neg]
    ring_nf
    exact Complex.exp_zero
  have he := congrArg (fun y => phase e t • y) hc
  simpa only [g,smul_smul,h1,one_smul] using he

#print axioms phase_eq
#print axioms Dynamics.eigen_phase

end ADM.Split.Clock
