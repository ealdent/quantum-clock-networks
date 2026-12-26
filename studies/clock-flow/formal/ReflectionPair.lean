import ClockFlow.SustainedPrice
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! A real Hilbert-space version of the interval prediction problem.
v i j corresponds to z^j times column i on a symmetric circle lift.
Reflection sends degree j to 2n-j. No dimension or rank condition. -/
noncomputable section
namespace ClockFlow.Prediction
open Real Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Mirror (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℝ) where
  pos : 0 < q
  small : q < 1
  v : ι → ℕ → E
  R : ℕ → E →ₗᵢ[ℝ] E
  twice : ∀ n u, R n (R n u) = u
  flip : ∀ i n j, j ≤ 2*n → R n (v i j) = v i (2*n-j)

namespace Mirror
variable {q : ℝ} (H : Mirror E ι q)

def dif (i : ι) (j : ℕ) := H.v i j - q^j • H.v i 0
def constraints := span ℝ {u | ∃ i j, H.dif i j = u}
def reflect (n : ℕ) : End ℝ E := 1 + (H.R n).toLinearMap

theorem reflect_def (n : ℕ) (u : E) : H.reflect n u = u + H.R n u := rfl

theorem symmetric (n : ℕ) : (H.R n).toLinearMap.IsSymmetric := by
  intro u v
  have h := (H.R n).inner_map_map u (H.R n v)
  rw [H.twice] at h
  exact h

theorem self (n : ℕ) (u v : E) :
    inner ℝ (H.reflect n u) (H.reflect n v) = 2*inner ℝ u (H.reflect n v) := by
  have h : inner ℝ (H.R n u) v = inner ℝ u (H.R n v) := H.symmetric n u v
  rw [reflect_def,reflect_def,inner_add_left,inner_add_right,inner_add_right,
    (H.R n).inner_map_map,h]
  ring

theorem bound (n : ℕ) (v : E) : ‖H.reflect n v‖ ≤ 2*‖v‖ := by
  rw [reflect_def,two_mul]
  simpa using norm_add_le v (H.R n v)

def weight (q : ℝ) (n j : ℕ) := q^j+q^(2*n-j)
def seed (n : ℕ) (i : ι) := (1+q^(2*n))⁻¹ • H.reflect n (H.v i 0)
def relation (n : ℕ) (i : ι) (j : ℕ) :=
  H.reflect n (H.v i j)-weight q n j • H.seed n i
def tests (n : ℕ) := span ℝ {u | ∃ i j, j ≤ n ∧ H.relation n i j = u}

variable [CompleteSpace E]

def rest (i : ι) := H.constraintsᗮ.starProjection (H.v i 0)
def best (n : ℕ) (i : ι) := (H.tests n)ᗮ.starProjection (H.seed n i)

theorem orth (i j : ι) (n : ℕ) :
    inner ℝ (H.rest i) (H.v j n) = q^n * inner ℝ (H.rest i) (H.v j 0) := by
  have h : H.rest i ∈ H.constraintsᗮ := by
    rw [rest,starProjection_apply]
    exact Subtype.property _
  have e := (H.constraints.mem_orthogonal' _).mp h (H.dif j n)
    (subset_span ⟨j,n,rfl⟩)
  rwa [dif,inner_sub_right,real_inner_smul_right,sub_eq_zero] at e

theorem packet (n : ℕ) (i j : ι) (k : ℕ) (h : k ≤ 2*n) :
    inner ℝ (H.rest i) (H.reflect n (H.v j k)) =
      weight q n k * inner ℝ (H.rest i) (H.v j 0) := by
  rw [reflect_def,H.flip j n k h,inner_add_right,H.orth i j k,H.orth i j (2*n-k),weight,add_mul]

theorem incident (n : ℕ) (i j : ι) :
    inner ℝ (H.rest i) (H.seed n j) = inner ℝ (H.rest i) (H.v j 0) := by
  have p := H.pos
  rw [seed,real_inner_smul_right,H.packet _ _ _ _ (Nat.zero_le _),weight,pow_zero,
    Nat.sub_zero,inv_mul_cancel_left₀ (by positivity)]

end Mirror
end ClockFlow.Prediction
