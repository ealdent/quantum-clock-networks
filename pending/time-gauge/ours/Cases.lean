import Corrections
import Hands
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **Cases that meet the hypotheses.** Sound comparisons whose loops do not close, with the bound of `Compared.Sound.price` reached exactly. And comparisons that lose nothing and whose loops fail by numbers, which are not sound before they are corrected. -/
namespace Cases
open scoped InnerProductSpace ComplexConjugate
open Compared

/-- Three hands in a plane: the second one stands between the first and the third, which are at a right angle. -/
noncomputable def vec : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
  ![EuclideanSpace.single 0 1, (3 / 5 : ℂ) • EuclideanSpace.single 0 1 + (4 / 5 : ℂ) • EuclideanSpace.single 1 1, EuclideanSpace.single 1 1]

/-- The comparisons of these three hands, for a universe with one state. -/
noncomputable def lossy (i j : Fin 3) : ℂ →L[ℂ] ℂ := ⟪vec i, vec j⟫_ℂ • 1

theorem vec_inner (i j : Fin 3) : ⟪vec i, vec j⟫_ℂ = ![![1, 3 / 5, 0], ![3 / 5, 1, 4 / 5], ![0, 4 / 5, 1]] i j := by
  fin_cases i <;> fin_cases j <;> simp [vec, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left] <;> (simp only [Complex.conj_ofNat]; try norm_num)

/-- **Sound comparisons whose loops do not close.** These comparisons are sound. Comparing the third clock with the second directly differs from comparing it through the first, and the difference is exactly as large as `Compared.Sound.price` allows. -/
theorem loss : Sound lossy ∧ lossy 2 1 ≠ lossy 2 0 * lossy 0 1 ∧ ‖lossy 2 1 1 - lossy 2 0 (lossy 0 1 1)‖ ^ 2 = ‖(1 : ℂ)‖ ^ 2 - ‖lossy 0 1 1‖ ^ 2 := by
  have s : Sound lossy := of_hands (fun i => LinearMap.toSpanSingleton ℂ _ (vec i))
    (fun i x y => by
      simp only [LinearMap.toSpanSingleton_apply, inner_smul_left, inner_smul_right, vec_inner]
      fin_cases i <;> simp [mul_comm])
    (fun i j x y => by
      simp only [LinearMap.toSpanSingleton_apply, inner_smul_left, inner_smul_right, lossy, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul]
      simp only [RCLike.inner_apply]
      ring)
  have v : ∀ i j, lossy i j 1 = ![![1, 3 / 5, 0], ![3 / 5, 1, 4 / 5], ![0, 4 / 5, 1]] i j := fun i j => by simp [lossy, vec_inner]
  refine ⟨s, fun e => ?_, ?_⟩
  · have := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) e
    simp only [ContinuousLinearMap.mul_apply, v] at this
    simp [lossy, vec_inner] at this
  · rw [v, v]
    simp [lossy, vec_inner]
    norm_num

/-- Numbers of size one for the pairs of three clocks whose loops do not close. -/
noncomputable def θ (i j : Fin 3) : ℂ := if i = j then 1 else if i < j then Complex.I else -Complex.I

/-- Comparisons of three clocks, for a universe with one state, that lose nothing and whose loops fail by numbers. -/
noncomputable def bent (i j : Fin 3) : ℂ →L[ℂ] ℂ := θ i j • 1

theorem θ_norm (i j : Fin 3) : ‖θ i j‖ = 1 := by
  fin_cases i <;> fin_cases j <;> simp [θ]

theorem θ_conj (i j : Fin 3) : conj (θ i j) = θ j i := by
  fin_cases i <;> fin_cases j <;> simp [θ]

/-- **Loops that fail by numbers.** These comparisons lose nothing, each is the reverse of the other one, and every loop fails by a number of size one. They are not sound. So `Corrections.corrected` applies to them, and it is needed. -/
theorem numbers : (∀ i, bent i i = 1) ∧ (∀ i j x y, ⟪bent i j x, y⟫_ℂ = ⟪x, bent j i y⟫_ℂ) ∧ (∀ i j w, ‖bent i j w‖ = ‖w‖) ∧
    (∀ i j k, ∃ c : ℂ, ‖c‖ = 1 ∧ bent i j * bent j k = c • bent i k) ∧ ¬ Sound bent := by
  have self : ∀ i, bent i i = 1 := fun i => by simp [bent, θ]
  have back : ∀ i j x y, ⟪bent i j x, y⟫_ℂ = ⟪x, bent j i y⟫_ℂ := fun i j x y => by
    simp only [bent, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_left, inner_smul_right, θ_conj]
  have keeps : ∀ i j w, ‖bent i j w‖ = ‖w‖ := fun i j w => by simp [bent, θ_norm]
  refine ⟨self, back, keeps, fun i j k => ⟨θ i j * θ j k * conj (θ i k), by simp [θ_norm], ?_⟩, fun h => ?_⟩
  · have n : conj (θ i k) * θ i k = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, θ_norm]; simp
    ext
    simp only [bent, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
    linear_combination (-(θ i j * θ j k)) * n
  · have := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) (((lossless self back keeps).mp h) 0 1 2)
    simp [bent, θ, Complex.ext_iff] at this

/-- The hypotheses of `Compared.Sound.onward`, `Corrections.reference` and `Corrections.survives` hold together for the three hands in a plane, with the second clock as the reference and `g = 3 / 5`. -/
theorem near : Sound lossy ∧ ‖(1 : ℂ)‖ = 1 ∧ ∀ j, (3 / 5 : ℝ) ≤ ‖pair lossy 1 1 j‖ := by
  refine ⟨loss.1, by simp, fun j => ?_⟩
  fin_cases j <;> simp [pair, lossy, vec_inner] <;> norm_num

/-- **Zero points that differ.** For any zero points `φ` of size one, the comparisons `1` and `conj (φ i) * φ j • 1` both have loops that close and differ by numbers of size one. So the hypotheses of `Corrections.zero_points` hold together, and its freedom is really there. -/
theorem shifted {ι : Type*} (φ : ι → ℂ) (hφ : ∀ i, ‖φ i‖ = 1) :
    (∀ i j (x y : ℂ), ⟪((conj (φ i) * φ j) • (1 : ℂ →L[ℂ] ℂ)) x, y⟫_ℂ = ⟪x, ((conj (φ j) * φ i) • (1 : ℂ →L[ℂ] ℂ)) y⟫_ℂ) ∧
      (∀ i j k, ((conj (φ i) * φ j) • (1 : ℂ →L[ℂ] ℂ)) * ((conj (φ j) * φ k) • (1 : ℂ →L[ℂ] ℂ)) = (conj (φ i) * φ k) • (1 : ℂ →L[ℂ] ℂ)) ∧ ∀ i j, ‖conj (φ i) * φ j‖ = 1 := by
  have n : ∀ j, φ j * conj (φ j) = 1 := fun j => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; simp
  refine ⟨fun i j x y => ?_, fun i j k => ?_, fun i j => by rw [norm_mul, RCLike.norm_conj, hφ, hφ, one_mul]⟩
  · simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, inner_smul_left, inner_smul_right, map_mul, Complex.conj_conj]
    ring
  · ext
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
    linear_combination (conj (φ i) * φ k) * n j

#print axioms vec_inner
#print axioms loss
#print axioms θ_norm
#print axioms θ_conj
#print axioms numbers
#print axioms near
#print axioms shifted
end Cases
