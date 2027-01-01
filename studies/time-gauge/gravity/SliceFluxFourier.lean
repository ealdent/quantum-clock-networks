import SliceFluxIntegration

/-! # Flux of an individual Fourier component -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
/-- Flux of a conservation-law mode. In the equal-frequency case the
    second Stokes argument kills the slope term instead of dividing by zero. -/
theorem Fourier (T : R) (w : ℝ) (p : Lattice) (r d : ℝ) (v : Point)
    (h : radial p v = w*d) :
    avg (face T d v * C T w p r) =
      if w = 0 ∧ p = 0 then d * Real.cos r else 0 := by
  rw [face_rule]
  by_cases hw : w = 0
  · subst w
    rw [resonance,h,still]
    by_cases hp : p = 0 <;> simp [hp]
  rw [if_neg (fun h => hw h.1),sub_eq_zero]
  have he := cancel T w p r v
  rw [h,mul_assoc] at he
  exact (mul_left_cancel₀ hw he).symm

theorem minus (p q : Lattice) (v : Point) :
    radial (p-q) v = radial p v - radial q v := by
  simp [radial,sub_mul,Finset.sum_sub_distrib]

theorem plus (p q : Lattice) (v : Point) :
    radial (p+q) v = radial p v + radial q v := by
  simp [radial,add_mul,Finset.sum_add_distrib]

theorem C_product (T : R) (w u : ℝ) (p q : Lattice) (r s : ℝ) :
    (2:ℝ) • (C T w p r * C T u q s) =
      C T (w-u) (p-q) (r-s) + C T (w+u) (p+q) (r+s) := by
  apply eval_ext
  intro x
  have h₁ : arg T (w-u) (p-q) (r-s) x = arg T w p r x - arg T u q s x := by
    unfold arg
    change _ - radial (p-q) x + _ = _ - radial p x + _ - (_ - radial q x + _)
    rw [minus]
    ring
  have h₂ : arg T (w+u) (p+q) (r+s) x = arg T w p r x + arg T u q s x := by
    unfold arg
    change _ - radial (p+q) x + _ = _ - radial p x + _ + (_ - radial q x + _)
    rw [plus]
    ring
  rw [map_smul,map_mul,map_add,smul_eq_mul,C_eval,C_eval,C_eval,C_eval,h₁,h₂,
    Real.cos_sub,Real.cos_add]
  ring

#print axioms Fourier
#print axioms minus
#print axioms plus
#print axioms C_product

end ADM.Slice.GraphFlux
