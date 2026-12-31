import SignalInfo.Extension.Sections

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {p : Fin n → ℝ} {d : ℕ} {b : HilbertBasis ℕ ℂ H}

/-- No basis or enumeration is used in this set. The test space ranges
over all finite orthonormal families, including the empty family. -/
def sectionValues {X Y : H →L[ℂ] H} (x : 0 ≤ X) (y : 0 ≤ Y) : Set ℝ :=
  {r | ∃ (d : ℕ) (v : Fin d → H), Orthonormal ℂ v ∧
    relative (sectionPos x v) (sectionPos y v) = r}

def opMix (p : Fin n → ℝ) (R : Fin n → H →L[ℂ] H) := ∑ i, p i • R i

theorem opMixPos (hp : ∀ i, 0 < p i) {R : Fin n → H →L[ℂ] H} (r : ∀ i, 0 ≤ R i) :
    0 ≤ opMix p R := sum_nonneg fun i _ => smul_nonneg (hp i).le (r i)

omit [CompleteSpace H] in
theorem sectionMix (p : Fin n → ℝ) (R : Fin n → H →L[ℂ] H) (v : Fin d → H) :
    sectionOf (opMix p R) v = ∑ i, p i • sectionOf (R i) v := by
  ext i j
  simp only [sectionOf,opMix,Matrix.of_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,inner_sum,Matrix.sum_apply,Matrix.smul_apply]
  exact sum_congr rfl fun k _ => by rw [← Complex.coe_smul,inner_smul_right,Complex.real_smul]

theorem sectionKernel (hp : ∀ i, 0 < p i) {R : Fin n → H →L[ℂ] H} (r : ∀ i, 0 ≤ R i)
    (v : Fin d → H) (i : Fin n) (w : Fin d → ℂ)
    (h : sectionOf (opMix p R) v *ᵥ w = 0) : sectionOf (R i) v *ᵥ w = 0 := by
  have z := ((sectionPos (opMixPos hp r) v).dotProduct_mulVec_zero_iff w).mpr h
  rw [sectionMix,Matrix.sum_mulVec,dotProduct_sum] at z
  have a (j : Fin n) : 0 ≤ star w ⬝ᵥ (p j • sectionOf (R j) v) *ᵥ w :=
    ((sectionPos (r j) v).smul (hp j).le).2 w
  have e := (sum_eq_zero_iff_of_nonneg (fun j _ => a j)).mp z i (mem_univ i)
  have f := (((sectionPos (r i) v).smul (hp i).le).dotProduct_mulVec_zero_iff w).mp e
  rw [smul_mulVec] at f
  exact (smul_eq_zero.mp f).resolve_left (hp i).ne'

/-- Only defined for a member against its own positive-prior average.
The supremum is finite for states by the compression theorem below. -/
def operatorD (hp : ∀ i, 0 < p i) {R : Fin n → H →L[ℂ] H} (r : ∀ i, 0 ≤ R i)
    (i : Fin n) := sSup (sectionValues (r i) (opMixPos hp r))

def opChi (hp : ∀ i, 0 < p i) {R : Fin n → H →L[ℂ] H} (r : ∀ i, 0 ≤ R i) :=
  ∑ i, p i * operatorD hp r i

theorem cornerValue (hp : ∀ i, 0 < p i) (R : Fin n → State b) (i : Fin n) (m : ℕ) :
    let v := fun a : Fin m => b a
    relative (sectionPos (R i).pos v)
      (sectionPos (opMixPos hp (fun j => (R j).pos)) v) =
      cutD (coordinates ∘ R) hp m i := by
  intro v
  have e := sectionMix p (fun j => (R j).op) v
  change _ = mean p (coordinates ∘ R) m at e
  exact (show ∀ (Y Z : CMat (Fin m)) (y : Y.PosSemidef) (z : Z.PosSemidef), Y = Z →
    relative (sectionPos (R i).pos v) y = relative (sectionPos (R i).pos v) z from
    by rintro Y _ y z rfl; rfl) _ _ _ _ e

end SignalRead.Extension
