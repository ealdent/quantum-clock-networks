import GowdyBitsBase
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! # Uniqueness and the parallelogram identity for infinite binary records

The prefix laws determine every finite measure on the record space.
Consequently the finite instrument identity holds for the measures
themselves, including the case of unnormalized inputs. -/

noncomputable section
namespace ADM.Gowdy.Binary
open MeasureTheory Set
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000

/-- Equality of real weights of all finite prefix events implies equality
of the record measures. -/
theorem record_ext {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n (S : Finset (Fin n → Bool)),
      μ.real {ω | Bits.prefix n ω ∈ S} = ν.real {ω | Bits.prefix n ω ∈ S}) :
    μ = ν := by
  classical
  have eq (s : Set (ℕ → Bool)) (hs : s ∈ measurableCylinders (fun _ : ℕ => Bool)) :
      μ s = ν s := by
    rw [measurableCylinders_nat] at hs
    simp only [mem_iUnion, mem_singleton_iff] at hs
    obtain ⟨n, T, _, rfl⟩ := hs
    let pick (e : Fin (n+1) → Bool) (i : Finset.Iic n) : Bool :=
      e ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
    let S : Finset (Fin (n+1) → Bool) := Finset.univ.filter (fun e => pick e ∈ T)
    have he : cylinder (α := fun _ : ℕ => Bool) (Finset.Iic n) T =
        {ω | Bits.prefix (n+1) ω ∈ S} := by
      ext ω
      simp only [mem_cylinder, mem_setOf_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [he]
    exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (h (n+1) S)
  exact ext_of_generate_finite (measurableCylinders (fun _ : ℕ => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders eq
    (eq univ (univ_mem_measurableCylinders _))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : ℕ → H ≃ₗᵢ[ℂ] H} {P : H → Measure (ℕ → Bool)}
  [∀ x, IsFiniteMeasure (P x)]
  (hP : ∀ x n (S : Finset (Fin n → Bool)),
    (P x).real {ω | Bits.prefix n ω ∈ S} = (joint U n).mass x S)

private theorem add_real {μ ν : Measure (ℕ → Bool)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set (ℕ → Bool)) : (μ + ν).real S = μ.real S + ν.real S :=
  measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)

include hP

omit [∀ x, IsFiniteMeasure (P x)] in
theorem record_mass_univ (x : H) : (P x).real univ = ‖x‖^2 := by
  have he := hP x 0 Finset.univ
  simp only [Finset.mem_univ, setOf_true] at he
  exact he.trans ((joint U 0).unit x)

/-- Equality of measures obtained from the parallelogram identity on
each finite branch. -/
theorem record_parallelogram (x y : H) :
    P (x+y) + P (x-y) = P x + P x + (P y + P y) := by
  apply record_ext
  intro n S
  simp only [add_real, hP, Single.Instrument.mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Single.Instrument.born, map_add, map_sub]
  linarith only [parallelogram_law_with_norm ℂ ((joint U n).branch e x)
    ((joint U n).branch e y)]

theorem record_reflection (x y : H) :
    P x + P ((2:ℝ) • y - x) = P y + P y + (P (x-y) + P (x-y)) := by
  have h := record_parallelogram hP y (x-y)
  rw [show y + (x-y) = x by abel, show y - (x-y) = (2:ℝ) • y - x by rw [two_smul]; abel] at h
  exact h

/-- The bound applies to every set of infinite records. -/
theorem record_compare (x y : H) (S : Set (ℕ → Bool)) :
    (P x).real S ≤ 2 * (P y).real S + 2 * ‖x-y‖^2 := by
  have he := congrArg (fun μ : Measure (ℕ → Bool) => μ.real S) (record_reflection hP x y)
  simp only [add_real] at he
  have hu := measureReal_mono (μ := P (x-y)) (subset_univ S)
  rw [record_mass_univ hP] at hu
  have hp : 0 ≤ (P ((2:ℝ) • y - x)).real S := measureReal_nonneg
  linarith only [he, hu, hp]

#print axioms record_ext
#print axioms record_mass_univ
#print axioms record_parallelogram
#print axioms record_reflection
#print axioms record_compare

end ADM.Gowdy.Binary
