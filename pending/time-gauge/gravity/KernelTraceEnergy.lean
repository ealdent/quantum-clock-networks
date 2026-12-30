import KernelTraceMean
import KernelTracePolynomial

/-! # A positive quadratic input for the point-split normal

The input contains the amplitude and the integral of squared regular
kernel entries and their seven mixed spatial derivatives. The spatial
measure is the product of two uniform torus means.
-/
noncomputable section
namespace ADM.Quantum.KernelTrace
open TorusSpace TorusSpace.KernelTrace Wheeler
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 190000

def size (z : Q) (p : Poly L) : ℝ :=
  ∑ i : J, ∑ j : J, avg (rowMass p i j z)

theorem size_nonneg (z : Q) (p : Poly L) : 0 ≤ size z p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mean_nonneg _ fun x => by rw [rowMass_eval]; exact mass_nonneg _

def realEnergy (z : Q) (p : Poly L) :=
  region.calculus.val z p ^ 2 + size z p

theorem scalar_size (p : Poly L) : Scalar (fun z => size z p) :=
  Scalar.sum _ (fun i z => ∑ j : J, avg (rowMass p i j z))
    (fun i => Scalar.sum _ (fun j z => avg (rowMass p i j z))
      (fun j => (local_rowMass p i j).mean))

theorem scalar_realEnergy (p : Poly L) : Scalar (fun z => realEnergy z p) :=
  (Scalar.val p).sq.add (scalar_size p)

theorem realEnergy_congr {p q : Poly L}
    (h : ∀ z, region.calculus.val z p = region.calculus.val z q) (z : Q) :
    realEnergy z p = realEnergy z q := by
  have e (i j : J) : rowMass p i j z = rowMass q i j z := by
    apply eval_ext
    intro x
    rw [rowMass_eval,rowMass_eval,region.row_eq z h]
  simp only [realEnergy,h,size,e]

def energy (z : Q) (p : Wave) : ℝ :=
  realEnergy z p.property.choose + realEnergy z p.property.choose_spec.choose

theorem energy_eval (z : Q) (a b : Poly L) :
    energy z (Domain.wave region.calculus.value a b) = realEnergy z a + realEnergy z b := by
  let p := Domain.wave region.calculus.value a b
  have e := Domain.amp_inj region.calculus.value
    (show Domain.amp region.calculus.value p.property.choose p.property.choose_spec.choose =
      Domain.amp region.calculus.value a b from p.property.choose_spec.choose_spec)
  exact congrArg₂ (· + ·) (realEnergy_congr e.1 z) (realEnergy_congr e.2 z)

theorem energy_wave (p : Wave) : ∃ w : Wave, ∀ z : Q, w.val z = (energy z p : ℂ) := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  simp only [energy_eval]
  exact ((scalar_realEnergy a).add (scalar_realEnergy b)).wave

theorem norm_join (a b : ℝ) : ‖KernelControl.join a b‖ ^ 2 = a^2 + b^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,KernelControl.re_join,KernelControl.im_join,sq,sq]

theorem value_le (z : Q) (p : Wave) : ‖p.val z‖ ^ 2 ≤ energy z p := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  rw [KernelControl.wave_apply,norm_join,energy_eval,realEnergy,realEnergy]
  exact add_le_add (le_add_of_nonneg_right (size_nonneg z a))
    (le_add_of_nonneg_right (size_nonneg z b))

theorem energy_nonneg (z : Q) (p : Wave) : 0 ≤ energy z p :=
  (sq_nonneg _).trans (value_le z p)

def coeff (N : R) (z : Q) (i j : J) : R := (kernel N).A z (Pi.single j 1) i

def coeffSize (N : R) (z : Q) := ∑ i : J, ∑ j : J, avg ((coeff N z i j)^2)

theorem coeffSize_nonneg (N : R) (z : Q) : 0 ≤ coeffSize N z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => avg_sq_nonneg _

theorem scalar_coeffSize (N : R) : Scalar (coeffSize N) := by
  refine Scalar.sum _ (fun i z => ∑ j : J, avg ((coeff N z i j)^2)) fun i =>
    Scalar.sum _ (fun j z => avg ((coeff N z i j)^2)) fun j => ?_
  simp only [pow_two]
  exact ((LocalSum.symbol N i j).mul (LocalSum.symbol N i j)).mean

def potential (u : Interaction) (Λ : ℝ) (N : R) (z : Q) : ℝ :=
  avg (region.read z (potentialDensity u Λ N))

def weight (u : Interaction) (Λ : ℝ) (N : R) (z : Q) : ℝ :=
  1 + (traceConstant * coeffSize N z + (potential u Λ N z)^2)

theorem weight_pos (u : Interaction) (Λ : ℝ) (N : R) (z : Q) : 0 < weight u Λ N z :=
  add_pos_of_pos_of_nonneg one_pos
    (add_nonneg (mul_nonneg traceConstant_pos.le (coeffSize_nonneg N z)) (sq_nonneg _))

theorem weight_wave (u : Interaction) (Λ : ℝ) (N : R) :
    ∃ w : Wave, ∀ z : Q, w.val z = (weight u Λ N z : ℂ) :=
  ((Scalar.constant 1).add (((Scalar.constant traceConstant).mul (scalar_coeffSize N)).add
    (Scalar.avg (potentialDensity u Λ N)).sq)).wave

#print axioms energy_wave
#print axioms value_le
#print axioms energy_nonneg
#print axioms weight_pos
#print axioms weight_wave
end ADM.Quantum.KernelTrace
