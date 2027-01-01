import GowdyCrossRecoverParts
import GowdyCrossRecoverSmooth

/-! # The two pairs of slopes for the original wave fields

The first time derivative restores the derivative of log T. Multiplying
both characteristic components of the second wave by exp(log T − φ)
removes the connection term in their compatibility equation. -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

def phiRate (u : Bundle) : Field := fun p => timePart u true p + 1/p.1

theorem phiRate_smooth (hu : ∀ i, Smooth1 (u i)) : Smooth1 (phiRate u) :=
  fun p hp => (timePart_smooth hu true p hp).add (contDiffAt_const.div contDiffAt_fst hp.ne')

theorem phiRate_periodic (hv : Global u) : Periodic (phiRate u) := by
  intro t ht x
  simp only [phiRate,timePart_periodic hv true t ht x]

theorem phi_closed (hu : ∀ i, Smooth1 (u i)) (h : Transport u)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (spacePart u true) p = dx (phiRate u) p :=
  (part_closed hu h p hp).trans (((timePart_smooth hu true).x p hp).add_const (1/p.1)).deriv.symm

def unweight (φ : Field) : Field := fun p => exp (log p.1 - φ p)

def psiRate (u : Bundle) (φ : Field) : Field := fun p => unweight φ p * timePart u false p

def psiSlope (u : Bundle) (φ : Field) : Field := fun p => unweight φ p * spacePart u false p

theorem unweight_smooth (hφ : Smooth2 φ) : Smooth1 (unweight φ) := by
  intro p hp
  have hd : ContDiffAt ℝ 1 φ p := (hφ.at_point p hp).of_le (by norm_num)
  exact ((contDiffAt_fst.log hp.ne').sub hd).exp

theorem psiRate_smooth (hu : ∀ i, Smooth1 (u i)) (hφ : Smooth2 φ) : Smooth1 (psiRate u φ) :=
  fun p hp => (unweight_smooth hφ p hp).mul (timePart_smooth hu false p hp)

theorem psiSlope_smooth (hu : ∀ i, Smooth1 (u i)) (hφ : Smooth2 φ) : Smooth1 (psiSlope u φ) :=
  fun p hp => (unweight_smooth hφ p hp).mul (spacePart_smooth hu false p hp)

theorem psiRate_periodic (hv : Global u) (hφ : Periodic φ) : Periodic (psiRate u φ) := by
  intro t ht x
  simp only [psiRate,unweight,hφ t ht x,timePart_periodic hv false t ht x]

theorem psi_closed (hu : ∀ i, Smooth1 (u i)) (h : Transport u)
    (hg : Gradient φ (phiRate u) (spacePart u true)) (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (psiSlope u φ) p = dx (psiRate u φ) p := by
  have ht : dt (psiSlope u φ) p =
      unweight φ p * (p.1⁻¹ - phiRate u p) * spacePart u false p +
      unweight φ p * dt (spacePart u false) p :=
    ((((Real.hasDerivAt_log hp.ne').sub (hg.time p hp)).exp).mul
      ((spacePart_smooth hu false).t p hp)).deriv
  have hx : dx (psiRate u φ) p =
      unweight φ p * (0 - spacePart u true p) * timePart u false p +
      unweight φ p * dx (timePart u false) p :=
    ((((hasDerivAt_const p.2 (log p.1)).sub (hg.space p hp)).exp).mul
      ((timePart_smooth hu false).x p hp)).deriv
  rw [ht,hx,part_weighted hu h p hp,phiRate]
  ring

theorem exp_sub_cancel (a b c : ℝ) : exp (a-b) * (exp (b-a) * c) = c := by
  rw [← mul_assoc,← exp_add,show a-b+(b-a) = 0 by ring,exp_zero,one_mul]

theorem initial_rates (hi : Starts u s (initial s d e)) (x : ℝ) (ht : φ (s,x) = d.g x) :
    phiRate u (s,x) = d.p x/s ∧ psiRate u φ (s,x) = e.p x/s ∧
    psiSlope u φ (s,x) = deriv e.g x := by
  obtain ⟨ht₁,_,ht₂,hx₂⟩ := start_parts hi x
  simp only [phiRate,psiRate,psiSlope,unweight,ht₁,ht₂,hx₂,ht,exp_sub_cancel,sub_add_cancel,
    and_self]

#print axioms phiRate
#print axioms phiRate_smooth
#print axioms phiRate_periodic
#print axioms phi_closed
#print axioms unweight
#print axioms psiRate
#print axioms psiSlope
#print axioms unweight_smooth
#print axioms psiRate_smooth
#print axioms psiSlope_smooth
#print axioms psiRate_periodic
#print axioms psi_closed
#print axioms exp_sub_cancel
#print axioms initial_rates

end ADM.Gowdy.Cross.Char
