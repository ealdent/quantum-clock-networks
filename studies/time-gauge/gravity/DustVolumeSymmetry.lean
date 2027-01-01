import DustVolumeBounds

/-!
# A positive inner product obstruction inside the spatial kernel

No form on the larger polynomial domain is assumed. A real commutator
eigenvalue fixes a matrix element of the failure of volume symmetry.
The independent three-pair test involves only 1, V, V² and H-images.
-/
noncomputable section
namespace ADM.Quantum.Dust
open FieldTest Wheeler Wheeler.Positivity
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000

variable (u : Interaction) (Λ : ℝ)
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {j : spatialKernel →ₗ[ℂ] K}

abbrev volumeError (j : spatialKernel →ₗ[ℂ] K) :=
  defect (W := ↥spatialKernel) (K := K) j reducedVolume

theorem volume_square_eigen :
    comm (reducedH u Λ) reducedVolume (reducedVolume (reducedVolume spatialSeed)) =
      (3/2 : ℂ) • reducedVolume (reducedVolume spatialSeed) := by
  have e := volume_eigen u Λ 2
  rw [show volumePower 2 = reducedVolume (reducedVolume spatialSeed) from
    (volumePower_succ 1).trans (congrArg reducedVolume
      ((volumePower_succ 0).trans (congrArg reducedVolume volumePower_zero)))] at e
  norm_num at e
  exact e

theorem volume_orthogonal (hH : formSymmetric (V := ↥spatialKernel) (K := K) j (reducedH u Λ))
    (hV : formSymmetric (V := ↥spatialKernel) (K := K) j reducedVolume) :
    ⟪j spatialSeed,j (reducedVolume (reducedVolume spatialSeed))⟫_ℂ = 0 := by
  have e := comm_skew hH hV spatialSeed (reducedVolume (reducedVolume spatialSeed))
  rw [reduced_comm_seed, volume_square_eigen, map_zero, inner_zero_left, zero_add,
    map_smul, inner_smul_right] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

theorem reduced_volume_null (hH : formSymmetric (V := ↥spatialKernel) (K := K) j (reducedH u Λ))
    (hV : formSymmetric (V := ↥spatialKernel) (K := K) j reducedVolume) : j (reducedVolume spatialSeed) = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [hV spatialSeed (reducedVolume spatialSeed)]
  exact volume_orthogonal u Λ hH hV

theorem volume_not_symmetric (hj : Function.Injective j) (hH : formSymmetric (V := ↥spatialKernel) (K := K) j (reducedH u Λ)) :
    ¬ formSymmetric (V := ↥spatialKernel) (K := K) j reducedVolume := by
  intro hV
  have e := hj ((reduced_volume_null u Λ hH hV).trans (map_zero _).symm)
  exact spatialSeed_ne_zero (reducedVolume_injective (e.trans (map_zero _).symm))

/-- At least one of just three errors is at least 3/7 times the
squared norm of the volume wave. No bound on H is needed. -/
theorem volume_three_tests (hH : formSymmetric (V := ↥spatialKernel) (K := K) j (reducedH u Λ)) :
    (3/7 : ℝ) * ‖j (reducedVolume spatialSeed)‖ ^ 2 ≤
      max ‖volumeError j spatialSeed (reducedVolume spatialSeed)‖
        (max ‖volumeError j spatialSeed
          (reducedH u Λ (reducedVolume (reducedVolume spatialSeed)))‖
          ‖volumeError j (reducedH u Λ spatialSeed)
            (reducedVolume (reducedVolume spatialSeed))‖) :=
  three_defects_bound hH (reduced_comm_seed u Λ) (volume_square_eigen u Λ)

theorem volume_defect (hH : formSymmetric (V := ↥spatialKernel) (K := K) j (reducedH u Λ)) (n : ℕ) :
    (volumeError j (volumePower n) (reducedH u Λ (volumePower n))).re =
      3/4 * (n : ℝ) * ‖j (volumePower n)‖ ^ 2 :=
  defect_eigen hH (volume_eigen u Λ n)

/-- Even the failure of symmetry is unbounded relative to the product
of the two wave norms whenever H is bounded and symmetric. -/
theorem volume_defect_unbounded (hj : Function.Injective j)
    (hH : formSymmetric (V := ↥spatialKernel) (K := K) j (reducedH u Λ)) {a : ℝ}
    (hA : ∀ x, ‖j (reducedH u Λ x)‖ ≤ a * ‖j x‖) (b : ℝ) :
    ∃ n : ℕ, b * ‖j (volumePower n)‖ * ‖j (reducedH u Λ (volumePower n))‖ <
      ‖volumeError j (volumePower n) (reducedH u Λ (volumePower n))‖ := by
  obtain ⟨n,hn⟩ := high_power (|b| * a)
  have nz : j (volumePower n) ≠ 0 := fun e => volumePower_ne n (hj (e.trans (map_zero _).symm))
  refine ⟨n, ?_⟩
  let x := volumePower n
  calc
    b * ‖j x‖ * ‖j (reducedH u Λ x)‖ ≤ |b| * ‖j x‖ * ‖j (reducedH u Λ x)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ |b| * ‖j x‖ * (a * ‖j x‖) := mul_le_mul_of_nonneg_left (hA x) (by positivity)
    _ = |b| * a * ‖j x‖ ^ 2 := by ring
    _ < 3/4 * (n : ℝ) * ‖j x‖ ^ 2 :=
      mul_lt_mul_of_pos_right hn (sq_pos_of_pos (norm_pos_iff.mpr nz))
    _ = (volumeError j x (reducedH u Λ x)).re := (volume_defect u Λ hH n).symm
    _ ≤ _ := (le_abs_self _).trans (Complex.abs_re_le_norm _)

#print axioms volume_square_eigen
#print axioms volume_orthogonal
#print axioms reduced_volume_null
#print axioms volume_not_symmetric
#print axioms volume_three_tests
#print axioms volume_defect
#print axioms volume_defect_unbounded
end ADM.Quantum.Dust
