import Frontiers.path_capacity.extensions.DateSender

/-! Auxiliary translates on the entire real line. These enter the proof of the short-window bound, without adding any date or measurement to the experiment. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable (C : Clock d)

def evolve (s : ℝ) (P : CMat (Fin d)) := C.propagator s * P * (C.propagator s)ᴴ

theorem evolve_cell (s : ℝ) (P : CMat (Fin d)) (i j) :
    evolve C s P i j = P i j * wave ((C.energy i-C.energy j)*s) := by
  simp only [evolve,Clock.propagator,diagonal_conjTranspose,mul_diagonal,diagonal_mul,
    sub_mul,← wave_difference,Pi.star_apply]
  ring

theorem evolve_zero (P : CMat (Fin d)) : evolve C 0 P = P := by
  ext i j
  simp [evolve_cell,wave]

theorem evolve_add (s t : ℝ) (P : CMat (Fin d)) :
    evolve C s (evolve C t P) = evolve C (s+t) P := by
  ext i j
  rw [evolve_cell,evolve_cell,evolve_cell,mul_add,wave_add]
  ring

theorem adjoint (s : ℝ) : (C.propagator s)ᴴ = C.propagator (-s) := by
  ext i j
  by_cases t : i=j
  · subst j
    rw [conjTranspose_apply,Clock.propagator,Clock.propagator,diagonal_apply_eq,
      diagonal_apply_eq,mul_neg,wave_neg]
  rw [conjTranspose_apply,Clock.propagator,Clock.propagator,diagonal_apply_ne _ (Ne.symm t),
    diagonal_apply_ne _ t,star_zero]

theorem dual (s : ℝ) (S P : CMat (Fin d)) :
    value S (evolve C s P) = value (evolve C (-s) S) P := by
  unfold value evolve
  rw [adjoint C (-s),neg_neg,← adjoint C s,← Matrix.mul_assoc S,trace_mul_cycle,
    ← Matrix.mul_assoc]

theorem conserve (s : ℝ) (P : CMat (Fin d)) (h : C.quiet P) : evolve C s P = P := by
  ext i j
  rw [evolve_cell]
  by_cases e : C.energy i = C.energy j
  · simp [e,wave]
  rw [h _ _ e,zero_mul]

theorem state_pos (s : ℝ) {P : CMat (Fin d)} (p : P.PosSemidef) :
    (evolve C s P).PosSemidef := p.mul_mul_conjTranspose_same _

theorem state_trace (s : ℝ) (P : CMat (Fin d)) : (evolve C s P).trace = P.trace := by
  simp [trace,diag_apply,evolve_cell,wave]

end
end DateBit
