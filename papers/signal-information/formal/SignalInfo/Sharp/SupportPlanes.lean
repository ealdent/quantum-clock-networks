import SignalInfo.Sharp.Variational
import SignalInfo.GMT.Weights
import SignalInfo.GMT.Graph
import SignalInfo.GMT.Forward
import SignalInfo.Extension.Symmetry

/-! Supporting linear functionals for the inverse problem, directly from
the finite graph trace estimate. The Gibbs state has a free diagonal.
In particular, there is no optimization at prescribed overlap floors. -/
noncomputable section
namespace SignalRead.Sharp
open SignalInfo SignalLab SignalRead.GMT SignalRead.Extension Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {n : ℕ} {p : Fin n → ℝ} {w : Fin n → Fin n → ℝ}

private def halfWeight (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i < j then w i j / (2 * Real.sqrt (p i * p j)) else 0

/-- Split each unordered weight equally between the two directed entries.
The denominators use the requested prior, even for a free-diagonal test. -/
def supportMatrix (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) : RMat (Fin n) :=
  Matrix.of fun i j => halfWeight p w i j + halfWeight p w j i

theorem supportDiagonal (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (i : Fin n) :
    supportMatrix p w i i = 0 := by simp [supportMatrix,halfWeight]

theorem supportHermitian (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    (supportMatrix p w).IsHermitian := by
  ext i j
  simp [supportMatrix,add_comm]

theorem supportEntries (hw : ∀ i j, i < j → 0 ≤ w i j) (i j : Fin n) :
    0 ≤ supportMatrix p w i j := by
  have h (u v : Fin n) : 0 ≤ halfWeight p w u v := by
    unfold halfWeight
    split
    · exact div_nonneg (hw u v ‹_›) (by positivity)
    exact le_rfl
  exact add_nonneg (h i j) (h j i)

/-- The linear score equals the symmetric entry pairing. -/
theorem supportPairing (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    {G : RMat (Fin n)} (g : G.IsHermitian) :
    (∑ i, ∑ j, supportMatrix p w i j * G i j) = gramObjective p w G := by
  have e : (∑ i, ∑ j, halfWeight p w j i * G i j) =
      ∑ i, ∑ j, halfWeight p w i j * G i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show G j i = G i j by simpa using g.apply i j]
  simp only [supportMatrix,of_apply,add_mul,sum_add_distrib,e]
  change _ = ∑ i, ∑ j ∈ Finset.Ioi i, w i j * (G i j / Real.sqrt (p i * p j))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.filter_lt_eq_Ioi,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [halfWeight,if_pos h]
    ring
  simp [halfWeight,h]

/-- Pairing with the test Hamiltonian, with no constraint on the diagonal
of the comparison matrix. -/
theorem supportTrace (p : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (d : Fin n → ℝ)
    (t : ℝ) {G : RMat (Fin n)} (g : G.IsHermitian) :
    (G * (diagonal d + t • supportMatrix p w)).trace =
      (∑ i, d i * G i i) + t * gramObjective p w G := by
  rw [trace_mul_comm,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    ← supportPairing p w g]
  simp only [Matrix.trace,diag_apply,diagonal_mul]
  congr 2
  simp only [Matrix.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show G j i = G i j by simpa using g.apply i j]

/-- The price in the graph entropy bound is exactly the weighted mixed
score plus the independent diagonal term. -/
theorem supportPrice (hp : ∀ i, 0 < p i) (w : Fin n → Fin n → ℝ)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E)
    (d : Fin n → ℝ) (t : ℝ) :
    price p (fidelities R) (diagonal d + t • supportMatrix p w) =
      (∑ i, d i * p i) + t * weightedRoot w R := by
  let F : RMat (Fin n) := Matrix.of fun i j => Real.sqrt (p i * p j) * fidelities R i j
  have f : F.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,F,of_apply,star_trivial,fidelities]
    rw [mul_comm (p j),root_symm]
  have e : weightedRoot w R = gramObjective p w F := by
    change _ = pairSum w (fun i j => Real.sqrt (p i * p j) * fidelities R i j /
      Real.sqrt (p i * p j))
    simp only [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (mul_pos (hp _) (hp _))).ne']
    rfl
  rw [price,e,← supportPairing p w f]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp [supportDiagonal,mul_comm]
  · rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [supportDiagonal]
    simp [h,F,mul_assoc]

/-- The off-diagonal sign restriction holds at every nonnegative slope.
There is no sign restriction on the diagonal coefficients. -/
theorem supportAdmissible (p : Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (d : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (diagonal d + t • supportMatrix p w).IsHermitian ∧
      Off (diagonal d + t • supportMatrix p w) := by
  constructor
  · apply (isHermitian_diagonal d).add
    rw [IsHermitian,conjTranspose_smul,star_trivial,(supportHermitian p w).eq]
  intro i j ne
  simpa [ne] using mul_nonneg ht (supportEntries (p := p) hw i j)

/-- Gibbs' variational formula at the weighted test. The normalized
exponential is entrywise nonnegative. It maximizes the functional over
all real densities, including those with a different diagonal from p. -/
theorem supportMaximum [NeZero n] (p : Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (d : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let K := diagonal d + t • supportMatrix p w
    let G := thermal K
    G.PosSemidef ∧ G.trace = 1 ∧ (∀ i j, 0 ≤ G i j) ∧
      logZr K = (∑ i, d i * G i i) + t * gramObjective p w G + seriesEntropy G ∧
      ∀ H : RMat (Fin n), H.PosSemidef → H.trace = 1 →
        (∑ i, d i * H i i) + t * gramObjective p w H + seriesEntropy H ≤ logZr K := by
  intro K G
  obtain ⟨k,o⟩ := supportAdmissible p hw d ht
  refine ⟨(thermalPD k).posSemidef,thermalMass k,heatNonneg k o,?_,?_⟩
  · rw [← supportTrace p w d t (thermalPD k).isHermitian,add_comm]
    exact (thermalValue k).symm
  intro H h tr
  rw [← supportTrace p w d t h.isHermitian,add_comm]
  exact realVar h tr k

/-- The graph trace hypothesis gives the required support inequality
before separation. This reduction uses only (i) → (ii) → (iii). -/
theorem weightedLogBound [NeZero n] (gmt : FiniteGMT)
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E)
    (d : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ i, d i * p i) + t * weightedRoot w R + R.chi hp ≤
      logZr (diagonal d + t • supportMatrix p w) := by
  obtain ⟨k,o⟩ := supportAdmissible p hw d ht
  have bound : EntropyBound := normalizedToEntropy (graphToNormalized (toWeights gmt))
  have b := bound R hp sp k o
  rw [cert,supportPrice hp] at b
  rw [add_comm]
  exact le_sub_iff_add_le.mp b

/-- For every diagonal coefficient vector and nonnegative score coefficient,
a real density meets the supporting halfspace through the ensemble's triple.
The diagonal is allowed to vary with the test. -/
theorem weightedHalfspace [NeZero n] (gmt : FiniteGMT)
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E)
    (d : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ G : RMat (Fin n), G.PosSemidef ∧ G.trace = 1 ∧ (∀ i j, 0 ≤ G i j) ∧
      (∑ i, d i * p i) + t * weightedRoot w R + R.chi hp ≤
        (∑ i, d i * G i i) + t * gramObjective p w G + seriesEntropy G := by
  obtain ⟨g,tr,nn,e,_⟩ := supportMaximum p hw d ht
  exact ⟨_,g,tr,nn,(weightedLogBound gmt hp sp hw R d t ht).trans_eq e⟩

end SignalRead.Sharp
