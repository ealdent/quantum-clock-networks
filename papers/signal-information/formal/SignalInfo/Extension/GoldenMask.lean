import SignalInfo.Extension.GoldenChain

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

open SignalInfo.BlockDomination SignalLab
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {K G : RMat (Fin n)} {R : Ensemble n E} {U : Blocks (Fin n) E}
  {q : Fin n → E → ℝ}

/-- In the local eigenbases the support projection removes the zero weights. -/
def liveProj (v : E → ℝ) : CMat E :=
  diagonal fun a => if v a = 0 then 0 else 1

omit [Fintype E] in
theorem liveHerm (v : E → ℝ) : (liveProj v).IsHermitian := by
  ext i j
  by_cases e : i = j
  · subst j; by_cases z : v i = 0 <;> simp [liveProj,z]
  simp [liveProj,e,Ne.symm e]

theorem liveIdem (v : E → ℝ) : liveProj v * liveProj v = liveProj v := by
  ext i j
  by_cases b : i = j
  · subst j; by_cases z : v i = 0 <;> simp [liveProj,z]
  simp [liveProj,b]

theorem liveSmall (v : E → ℝ) : ‖liveProj v‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (liveProj v)
  rw [(liveHerm v).eq,liveIdem] at h
  nlinarith [sq_nonneg (‖liveProj v‖ - 1)]

/-- Pad off-diagonal contractions by zero. Retain the identity for a
diagonal step so that the shifted block bound applies unchanged. -/
def cutEdges (q : Fin n → E → ℝ) (U : Blocks (Fin n) E) : Blocks (Fin n) E :=
  Matrix.of fun i j => if i = j then 1 else liveProj (q i) * U i j * liveProj (q j)

def fibreWeight (q : Fin n → E → ℝ) (z : Fin n × E) := q z.1 z.2

theorem cutOne (q : Fin n → E → ℝ) (U : Blocks (Fin n) E) (i) :
    cutEdges q U i i = 1 := by simp [cutEdges]

theorem cutAdj (q : Fin n → E → ℝ) (adj : ∀ i j, U j i = (U i j)ᴴ) (i j) :
    cutEdges q U j i = (cutEdges q U i j)ᴴ := by
  by_cases e : i = j
  · subst j; simp [cutEdges]
  simp only [cutEdges,of_apply,if_neg e,if_neg (Ne.symm e),adj i j,conjTranspose_mul,
    (liveHerm _).eq,Matrix.mul_assoc]

theorem cutSmall (q : Fin n → E → ℝ) (b : ∀ i j, i ≠ j → ‖U i j‖ ≤ 1)
    (i j : Fin n) (l : i ≠ j) : ‖cutEdges q U i j‖ ≤ 1 := by
  rw [cutEdges,of_apply,if_neg l]
  exact (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans
    (mul_le_one₀ (liveSmall _) (norm_nonneg _) (b i j l))) (norm_nonneg _) (liveSmall _))

theorem cutPreserves (q : Fin n → E → ℝ) (U : Blocks (Fin n) E) (K : RMat (Fin n)) :
    let T := flat (coupled K (cutEdges q U))
    let v := fibreWeight q
    T * includeQ v = includeQ v * restrictQ v T := by
  intro T v
  apply stableRestriction
  rintro ⟨i,a⟩ ⟨j,b⟩ (z : q i a = 0) (h : q j b ≠ 0)
  by_cases e : i = j
  · subst j
    have l : a ≠ b := fun t => h (t ▸ z)
    simp [T,flat,coupled,cutOne,l]
  simp [T,flat,coupled,cutEdges,e,liveProj,z]

theorem cutSame (q : Fin n → E → ℝ) (one : ∀ i, U i i = 1) (K : RMat (Fin n)) :
    restrictQ (fibreWeight q) (flat (coupled K (cutEdges q U))) =
      restrictQ (fibreWeight q) (flat (coupled K U)) := by
  ext ⟨⟨i,a⟩,h⟩ ⟨⟨j,b⟩,k⟩
  rw [restrictEntry,restrictEntry]
  change q i a ≠ 0 at h
  change q j b ≠ 0 at k
  by_cases e : i = j
  · subst j; simp [flat,coupled,cutOne,one]
  simp [flat,coupled,cutEdges,liveProj,e,h,k]

end SignalRead.Extension
