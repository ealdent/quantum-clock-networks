import Arise
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Complex.Basic

/- Finite quantum systems have no largest speed. -/
namespace Small
open Arise Light

variable {G : Type*} [AddCommGroup G] [Module ℝ G] {m : ℕ}
  {b : G →ₗ[ℝ] G →ₗ[ℝ] G} {see : G →ₗ[ℝ] (Fin (m + 1) → ℝ)} {C : Set (Fin (m + 1) → ℝ)}

/-- If all constraints keep one inner product of the constraints, the
    pattern of a spacetime with a largest speed is impossible. A boost would
    stretch the direction of a light ray, and nothing that keeps an inner
    product stretches anything. -/
theorem no_speed (three : 3 ≤ m) (W : Ordered b see C)
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) (κ : G → G → ℝ)
    (pos : ∀ x, x ≠ 0 → κ x x ≠ 0) (keep : ∀ h x, κ (b h x) x = 0) : False := by
  obtain ⟨Q, l, -, P⟩ := W.coordinates three many
  obtain ⟨p, Λ, sees, mixed, -⟩ := P.forced (by rw [Fintype.card_fin]; omega)
  let i : Fin (m + 1) := ⟨1, by omega⟩
  have i0 : (0 : Fin (m + 1)) ≠ i := fun h => by simpa [i] using congrArg Fin.val h
  have si : Light.sign m i = -1 := by
    have : i = Fin.succ ⟨0, by omega⟩ := rfl
    rw [this]; rfl
  have fixed : b (l 0 i) (p 0 - p i) = p 0 - p i := by
    rw [map_sub, mixed, mixed]
    simp only [Table.d, Table.δ, if_neg i0, if_neg i0.symm, if_true, si, mul_zero, zero_smul, mul_one]
    rw [show Light.sign m 0 = 1 from rfl]
    module
  refine pos (p 0 - p i) (fun h => ?_) (by have := keep (l 0 i) (p 0 - p i); rwa [fixed] at this)
  have := congrFun (congrArg (Q.symm.toLinearMap ∘ₗ see) h) 0
  rw [map_sub, sees, sees, map_zero] at this
  simp [Table.δ, i0] at this

/-- **No largest speed for finitely many states.** Let the constraints be
    finite Hermitian matrices, here multiplied by i, so that commutators stay
    in the set. Then idle constraints cannot respect a notion of later and be
    as many as an order allows. -/
theorem finite {N : Type*} [Fintype N] [DecidableEq N] (three : 3 ≤ m) (W : Ordered b see C)
    (many : (m + 1) * m ≤ 2 * Module.finrank ℝ (LinearMap.ker see)) (ρ : G →ₗ[ℝ] Matrix N N ℂ)
    (faithful : Function.Injective ρ) (rep : ∀ x y, ρ (b x y) = ρ x * ρ y - ρ y * ρ x)
    (hermitian : ∀ x, (ρ x).conjTranspose = -ρ x) : False := by
  refine no_speed three W many (fun x y => ((ρ x).conjTranspose * ρ y).trace.re) (fun x hx h => ?_) fun h x => ?_
  · refine hx (faithful ?_)
    rw [map_zero]
    have e : ((ρ x).conjTranspose * ρ x).trace.re = ∑ i, ∑ j, Complex.normSq (ρ x j i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    have h : ((ρ x).conjTranspose * ρ x).trace.re = 0 := h
    rw [e] at h
    ext j i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).mp h
      i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp h1 j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp h2
  · have : ((ρ (b h x)).conjTranspose * ρ x).trace = 0 := by
      rw [hermitian, rep, Matrix.neg_mul, Matrix.trace_neg, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle (ρ x),
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, sub_self, neg_zero]
    show ((ρ (b h x)).conjTranspose * ρ x).trace.re = 0
    rw [this]; rfl

#print axioms no_speed
#print axioms finite
end Small
