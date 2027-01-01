import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/- P projects on the space of physical vectors. Q k projects on the
   k-th reading of a dial. The dial is `neutral` when compressing a
   reading to the physical space gives a number c k times P. No reading
   is assumed to come before another, and no Hamiltonian is given. -/
namespace Propagator
variable {𝕜 A κ : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- The block of the physical projector between two readings. -/
def link (P : A) (Q : κ → A) (l k : κ) : A := Q l * P * Q k

/-- **Composition.** On a neutral dial the blocks of the physical
    projector compose like propagators, through any third reading. -/
theorem compose (P : A) (Q : κ → A) (c : κ → 𝕜) (idem : ∀ k, Q k * Q k = Q k)
    (code : ∀ k, P * Q k * P = c k • P) (m l k : κ) :
    link P Q m l * link P Q l k = c l • link P Q m k := by
  unfold link
  calc Q m * P * Q l * (Q l * P * Q k)
      = Q m * (P * (Q l * Q l) * P) * Q k := by simp only [mul_assoc]
    _ = Q m * (P * Q l * P) * Q k := by rw [idem]
    _ = c l • (Q m * P * Q k) := by
        rw [code, mul_smul_comm, smul_mul_assoc]

/-- The block from a reading to itself is a number times a projector. -/
theorem self (P : A) (Q : κ → A) (c : κ → 𝕜) (idem : ∀ k, Q k * Q k = Q k)
    (code : ∀ k, P * Q k * P = c k • P) (k : κ) :
    link P Q k k * link P Q k k = c k • link P Q k k := compose P Q c idem code k k k

/-- **Path sum.** For every physical projector and every complete dial,
    neutral or not, the blocks compose by a sum over all intermediate
    readings. The sum is not restricted to readings between the two ends. -/
theorem path_sum [Fintype κ] (P : A) (Q : κ → A) (pp : P * P = P)
    (idem : ∀ k, Q k * Q k = Q k) (res : ∑ m, Q m = 1) (l k : κ) :
    ∑ m, link P Q l m * link P Q m k = link P Q l k := by
  unfold link
  have e (m : κ) : Q l * P * Q m * (Q m * P * Q k) = Q l * P * Q m * (P * Q k) := by
    calc Q l * P * Q m * (Q m * P * Q k) = Q l * P * (Q m * Q m) * (P * Q k) := by
          simp only [mul_assoc]
      _ = Q l * P * Q m * (P * Q k) := by rw [idem]
  simp only [e]
  rw [← Finset.sum_mul, ← Finset.mul_sum, res, mul_one, mul_assoc (Q l), ← mul_assoc P, pp,
    ← mul_assoc]

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M] [Module A M] [IsScalarTower 𝕜 A M]

/-- **Transport.** The component of a physical vector at one reading
    determines its component at any other, by a map that does not depend
    on the vector. -/
theorem carries (P : A) (Q : κ → A) (c : κ → 𝕜) (idem : ∀ k, Q k * Q k = Q k)
    (code : ∀ k, P * Q k * P = c k • P) (x : M) (phys : P • x = x) (l k : κ) :
    link P Q l k • (Q k • x) = c k • (Q l • x) := by
  unfold link
  calc (Q l * P * Q k) • (Q k • x) = (Q l * P * (Q k * Q k)) • x := by
        rw [← mul_smul]; simp only [mul_assoc]
    _ = (Q l * (P * Q k * P)) • x := by
        rw [idem]
        conv_lhs => rw [← phys]
        rw [← mul_smul]; simp only [mul_assoc]
    _ = c k • (Q l • x) := by
        rw [code, mul_smul_comm, smul_assoc, mul_smul, phys]

/-- Conditioning on two different readings in succession, with nothing in
    between, gives zero. `a` and `b` stand for system operators, which
    commute with every reading. -/
theorem unprojected (Q : κ → A) (orth : ∀ l k, l ≠ k → Q l * Q k = 0) (a b : A)
    (cb : ∀ k, Q k * b = b * Q k) {l k : κ} (ne : l ≠ k) :
    Q l * b * (Q k * a) = 0 := by
  rw [cb l, mul_assoc, ← mul_assoc (Q l), orth l k ne, zero_mul, mul_zero]

/-- Returning to the physical space between the readings puts the
    propagator block between the two system operators. -/
theorem reprojected (P : A) (Q : κ → A) (a b : A)
    (cb : ∀ k, Q k * b = b * Q k) (l k : κ) :
    Q l * b * P * (Q k * a) = b * link P Q l k * a := by
  unfold link
  rw [cb l]
  simp only [mul_assoc]

#print axioms compose
#print axioms self
#print axioms path_sum
#print axioms carries
#print axioms unprojected
#print axioms reprojected
end Propagator
