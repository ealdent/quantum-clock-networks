import SplitIIDBound

/-! # The Gaussian pair recursion with a uniform error -/
noncomputable section
namespace ADM.Split.IID
open Finset
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι E : Type} [Ring E] [Algebra ℂ E]
variable {L : E →ₗ[ℂ] ℂ} {K : ι → E} {b : ι → ℂ} {V : ℂ} {B : ℕ → ℝ}
variable {T : Finset ι} {x : ι}
variable {D M δ : ℝ} {k : ℕ}

def pairCoeff (B : ℕ → ℝ) (V : ℂ) (k : ℕ) (M : ℝ) : ℝ :=
  coeff B 1 (k+1) 2 * M + ((k:ℝ)+1) * ‖V‖ * (coeff B 0 k 1 * M)

theorem pairCoeff_nonneg (B : ℕ → ℝ) (V : ℂ) (k : ℕ) (hM : 0 ≤ M) :
    0 ≤ pairCoeff B V k M :=
  add_nonneg (mul_nonneg (coeff_nonneg _ _ _ _) hM)
    (mul_nonneg (by positivity) (mul_nonneg (coeff_nonneg _ _ _ _) hM))

theorem norm_succ (k : ℕ) : ‖(k:ℂ)+1‖ = (k:ℝ)+1 := by
  simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (k+1)

/-- Extract the partner of one specified occurrence. Both the higher
multiplicities and restoring the omitted site cost another weight. -/
theorem Row.pair_error (h : Row L K b V B) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hT : (∑ x ∈ T, ‖b x‖^2) ≤ D) (hm : Bounded B V D k M) (hx : x ∈ T) :
    ‖L (K x * total K b T ^ (k+1)) - ((k:ℂ)+1) * V * b x * moment L K b T k‖ ≤
      ‖b x‖^2 * pairCoeff B V k M := by
  classical
  have hh := hm h hb (T.erase x) (erase_mass hT x)
  have ha := h.tail_bound (hb x) 1 (k+1) 2 (T := T.erase x) (M := M)
    (fun j hj => hh j (by omega))
  have hc := h.tail_bound (hb x) 0 k 1 (T := T.erase x) (M := M)
    (fun j hj => hh j (by omega))
  rw [pow_one] at hc
  have he : L (K x * total K b T ^ (k+1)) - ((k:ℂ)+1) * V * b x * moment L K b T k =
      tail L K b (T.erase x) x 1 (k+1) 2 -
      ((k:ℂ)+1) * V * b x * tail L K b (T.erase x) x 0 k 1 := by
    rw [h.pair_term hx,←h.erase_diff hx]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  refine (add_le_add ha (mul_le_mul_of_nonneg_left hc (norm_nonneg _))).trans_eq ?_
  rw [norm_mul,norm_mul,norm_succ,pairCoeff]
  ring

def covariance (V : ℂ) (b : ι → ℂ) (T : Finset ι) : ℂ := V * ∑ x ∈ T, b x ^ 2

theorem covariance_bound (V : ℂ) (hT : (∑ x ∈ T, ‖b x‖^2) ≤ D) :
    ‖covariance V b T‖ ≤ ‖V‖ * D := by
  rw [covariance,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simpa only [norm_pow] using hT

/-- Sum the chosen first occurrence over the row. The local quadratic
error now contains three weights of the same index. -/
theorem Row.recursion (h : Row L K b V B) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hT : (∑ x ∈ T, ‖b x‖^2) ≤ D) (hb : ∀ x, ‖b x‖ ≤ δ)
    (hM : 0 ≤ M) (hm : Bounded B V D k M) :
    ‖moment L K b T (k+2) - ((k:ℂ)+1) * covariance V b T * moment L K b T k‖ ≤
      D * pairCoeff B V k M * δ := by
  let f := fun x => L (K x * total K b T ^ (k+1)) -
    ((k:ℂ)+1) * V * b x * moment L K b T k
  have he : moment L K b T (k+2) - ((k:ℂ)+1) * covariance V b T * moment L K b T k =
      ∑ x ∈ T, b x * f x := by
    rw [moment_succ,covariance]
    simp only [f,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intros
    ring
  have hc := pairCoeff_nonneg B V k hM
  rw [he,mul_assoc D]
  apply weighted_bound (mul_nonneg hc hδ) hT
  intro x hx
  apply (h.pair_error (fun y => (hb y).trans hδ') hT hm hx).trans
  rw [sq,mul_assoc,mul_comm (pairCoeff B V k M)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb x) hc) (norm_nonneg _)

#print axioms pairCoeff_nonneg
#print axioms norm_succ
#print axioms Row.pair_error
#print axioms covariance_bound
#print axioms Row.recursion
end ADM.Split.IID
