import SignalInfo.Extension.GoldenSignal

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

theorem polarPrice (ob : obeys R c) (off : Off K) :
    price p c K ≤ price p (fidelities R) K := by
  unfold price
  refine add_le_add le_rfl (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  split
  next h =>
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ob i j h) (Real.sqrt_nonneg _)) (off i j h)
  exact le_rfl

variable [NeZero n] [Nonempty E]

/-- Tightness for any polar choice. The first three conclusions are on
the direct sum of supports, the final two in padded coordinates. -/
theorem goldenOptimal (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (k : K.IsHermitian) (off : Off K) (tr : (exp ℝ K).trace = 1)
    (ob : obeys R c) (eq : R.chi hp = cert p c K) (u : PolarEdges R p U) :
    let v := fibreWeight R.weights
    let T := flat (coupled K (cutEdges R.weights U))
    let A := restrictQ v (flat (coupled K U))
    let B := supportLog v
    Z (A+B) = 1 ∧ restrictQ v (R.density p) = exp ℝ (A+B) ∧
      Commute A B ∧ Commute T (D v) ∧ R.density p = exp ℝ T * D v := by
  dsimp only
  rw [← cutSame R.weights u.one K]
  haveI : Nonempty (Live (fibreWeight R.weights)) := hasSupport R
  refine goldenTight (R.density_pos p) (R.mass hp sp) (fun z => R.wt z.1 z.2)
    (signalZero R hp) (coupled_hermitian k (cutAdj _ u.adj)) (cutPreserves _ U K)
    ((SignalRead.partition R.weights R.wt R.normalized off
      (cutOne _ _) (cutSmall _ u.small)).trans_eq tr) ?_
  rw [goldenEnergy hp k off u,eq,cert,tr,Real.log_one]
  linarith only [polarPrice (p := p) ob off]

/-- The commutator estimate bounds a concrete obstruction to optimality
by the partition deficit, even for singular signals. -/
theorem goldenShortfall (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (k : K.IsHermitian) (off : Off K) (tr : (exp ℝ K).trace = 1)
    (ob : obeys R c) (u : PolarEdges R p U) :
    let v := fibreWeight R.weights
    let A := restrictQ v (flat (coupled K U))
    let B := supportLog v
    let X := exp ℝ ((2:ℝ)⁻¹ • A)
    let Y := exp ℝ ((2:ℝ)⁻¹ • B)
    hsSquare (X*Y-Y*X)/2 ≤ 1 - Z (A+B) ∧
      1 - Z (A+B) ≤ -Real.log (Z (A+B)) ∧
      -Real.log (Z (A+B)) ≤ cert p c K - R.chi hp := by
  intro v A B X Y
  haveI : Nonempty (Live v) := hasSupport R
  have a : A.IsHermitian := restrictSelfAdjoint v (coupled_hermitian k u.adj)
  have b : B.IsHermitian := supportLogHerm v
  obtain ⟨e,_,f⟩ := goldenBound hp sp k off u
  have r : Z (A+B) + hsSquare (X*Y-Y*X)/2 ≤ 1 := (goldenGap a b).trans (f.trans_eq tr)
  refine ⟨by linarith only [r],?_,?_⟩
  · linarith only [Real.log_le_sub_one_of_pos (Zpos (a.add b))]
  have d : R.chi hp + price p (fidelities R) K ≤ Real.log (Z (A+B)) := e
  rw [cert,tr,Real.log_one]
  linarith only [d,polarPrice (p := p) ob off]

end SignalRead.Extension
