import Frontiers.path_capacity.extensions.RemotePreparation

/-! Relate the energy-block and conditional-state formulas to the operator definitions. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

open scoped Kronecker
variable {C : Clock d}

omit [DecidableEq J] in
/-- Testing any observable against the remote output agrees with
the single product-observable Born formula on the actual joint state. -/
theorem born (ρ : CMat (Fin d × J)) (F : CMat J) (A : CMat (Fin d)) :
    (read ρ F * A).trace = (ρ * (A ⊗ₖ F)).trace := by
  simp only [trace,diag_apply,Matrix.mul_apply,read,Matrix.of_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  ring

def totalEnergy (C : Clock d) (g : J → ℝ) : CMat (Fin d × J) :=
  diagonal fun z => ((C.energy z.1 + g z.2 : ℝ) : ℂ)

theorem steady_iff (g : J → ℝ) (ρ : CMat (Fin d × J)) :
    totalEnergy C g * ρ = ρ * totalEnergy C g ↔
      ∀ i j a b, C.energy i + g a ≠ C.energy j + g b → ρ (i,a) (j,b) = 0 := by
  constructor
  · intro q i j a b h
    have k := congrArg (fun M => M (i,a) (j,b)) q
    simp only [totalEnergy,diagonal_mul,mul_diagonal] at k
    have n : ((C.energy i + g a : ℝ) : ℂ) ≠ ((C.energy j + g b : ℝ) : ℂ) :=
      by exact_mod_cast h
    exact (mul_eq_zero.mp (show (((C.energy i + g a : ℝ) : ℂ) - ↑(C.energy j + g b)) *
      ρ (i,a) (j,b) = 0 by rw [sub_mul,k,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr n)
  intro q
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [totalEnergy,diagonal_mul,mul_diagonal]
  by_cases h : C.energy i + g a = C.energy j + g b
  · rw [h,mul_comm]
  rw [q i j a b h,mul_zero,zero_mul]

theorem event_trace (μ : Measure Interval) [IsProbabilityMeasure μ] (s : Set Interval) : (event C μ s).trace = (μ.real s : ℂ) := by
  have k (i) : IntegrableOn (fun t => C.source.state t i i) s μ :=
    (sum_exists μ (C.source.regular.matrix_elem i i)).integrableOn
  have a := integral_finset_sum univ (fun i _ => k i)
  change (∫ t in s, (C.source.state t).trace ∂μ) = (event C μ s).trace at a
  rw [← a]
  simp [C.source.tr,Measure.real,Measure.restrict_apply]

end
end RemoteTime
