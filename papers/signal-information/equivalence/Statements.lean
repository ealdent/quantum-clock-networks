import Frontiers.signal_information.extensions.Replacement

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Independent edge transports. Missing edges may be filled with identities. -/
structure Connection (U : Blocks (Fin n) E) : Prop where
  one : ∀ i, U i i = 1
  adj : ∀ i j, U j i = (U i j)ᴴ
  unit : ∀ i j, U i j ∈ Matrix.unitaryGroup E ℂ

def site (B : Fin n → CMat E) : CMat (Fin n × E) := flat (Matrix.diagonal B)

def Z (H : CMat E) := (exp ℝ H).trace.re

def Off (K : RMat (Fin n)) := ∀ i j, i ≠ j → 0 ≤ K i j

/-- K = -tL in orthonormal coordinates. h is the vector of square roots of
the masses. Time is absorbed in the weights and B = -tV. -/
def GraphBound : Prop :=
  ∀ {n : ℕ} [NeZero n] {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {K : RMat (Fin n)} {U : Blocks (Fin n) E} {B : Fin n → CMat E},
    K.IsHermitian → Off K → (∃ h : Fin n → ℝ, (∀ i, 0 < h i) ∧ K *ᵥ h = 0) →
    Connection U → (∀ i, (B i).IsHermitian) →
    Z (flat (coupled K U) + site B) ≤ ∑ i, exp ℝ K i i * Z (B i)

/-- The logarithmic coordinates B_i have unit exponential trace. -/
def Normalized : Prop :=
  ∀ {n : ℕ} [NeZero n] {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    {K : RMat (Fin n)} {U : Blocks (Fin n) E} {B : Fin n → CMat E},
    K.IsHermitian → Off K → Connection U → (∀ i, (B i).IsHermitian) →
    (∀ i, Z (B i) = 1) → Z (flat (coupled K U) + site B) ≤ (exp ℝ K).trace

def fidelities (R : Ensemble n E) (i j : Fin n) := root (R.state i) (R.state j)

/-- The price in cert sums both orientations, so no factor two is missing. -/
def EntropyBound : Prop :=
  ∀ {n : ℕ} [NeZero n] {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]
    (R : Ensemble n E) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i), ∑ i, p i = 1 →
    ∀ {K : RMat (Fin n)}, K.IsHermitian → Off K → R.chi hp ≤ cert p (fidelities R) K

/-- Attained maximum, with the upper bound quantified over all output dimensions. -/
def SignalOptimum : Prop :=
  ∀ {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ i, 0 < p i), ∑ i, p i = 1 →
    ∀ {c : Fin n → Fin n → ℝ}, (∀ i j, c i j = c j i) →
    (∀ i j, i ≠ j → 0 ≤ c i j) → (∀ i j, i ≠ j → c i j ≤ 1) →
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      ceiling hp c (seriesEntropy G) ∧
      ∃ (x : Vectors n n) (u : SignalLab.Units x), gram p x = toComplex G ∧
        obeys (pureSignals u) c ∧ (pureSignals u).chi hp = seriesEntropy G

variable {K : RMat (Fin n)} {U : Blocks (Fin n) E} {B : Fin n → CMat E}

omit [Fintype E] [DecidableEq E] in
theorem siteHermitian (b : ∀ i, (B i).IsHermitian) : (site B).IsHermitian := by
  ext ⟨i,a⟩ ⟨j,d⟩
  by_cases h : i = j
  · subst j
    simpa [site,flat,comp_apply] using (b i).apply a d
  · simp [site,flat,comp_apply,h,Ne.symm h]

omit [DecidableEq E] in
theorem traceSite (X : CMat (Fin n × E)) (B : Fin n → CMat E) :
    (X * site B).trace.re = ∑ i, (blk X i i * B i).trace.re := by
  rw [site,trace_blocks,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ ne
    simp [diagonal_apply_ne _ ne]
  · simp

end SignalRead.GMT
