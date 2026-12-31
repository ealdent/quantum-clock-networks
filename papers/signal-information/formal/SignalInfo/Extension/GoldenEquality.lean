import SignalInfo.Extension.GoldenTrace

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

variable {X Y : CMat E}

theorem commuteDiagonal {r : E → ℝ} (h : Commute (D fun i => Real.exp (r i)) Y) :
    Commute (D r) Y := by
  change D r * Y = Y * D r
  ext i j
  have e := congrFun (congrFun h.eq i) j
  simp only [D,diagonal_mul,mul_diagonal] at e ⊢
  by_cases z : Y i j = 0
  · simp [z]
  rw [mul_comm (Y i j)] at e ⊢
  rw [Real.exp_injective (Complex.ofReal_inj.mp (mul_right_cancel₀ z e))]

theorem commuteFromExp (x : X.IsHermitian) (c : Commute (exp ℝ X) Y) : Commute X Y := by
  let U := x.eigenvectorUnitary
  let r := x.eigenvalues
  let V := U.valᴴ * Y * U.val
  have h : Commute (D fun i => Real.exp (r i)) V := by
    have t := congrArg (fun A => U.valᴴ * A * U.val) c.eq
    rw [exp_spec x] at t
    change U.valᴴ * (U.val * _ * U.valᴴ * Y) * U.val =
      U.valᴴ * (Y * (U.val * _ * U.valᴴ)) * U.val at t
    change _ * V = V * _
    simpa only [V,r,Matrix.mul_assoc,left,Matrix.mul_one,← Matrix.mul_assoc U.valᴴ U.val,
      Matrix.one_mul] using t
  have k := congrArg (fun A => U.val * A * U.valᴴ) (commuteDiagonal h).eq
  change X * Y = Y * X
  rw [show X = U.val * D r * U.valᴴ from spec x]
  simpa only [V,Matrix.mul_assoc,right,Matrix.mul_one,← Matrix.mul_assoc U.val U.valᴴ,
    Matrix.one_mul] using k

/-- Equality in Golden--Thompson, for arbitrary finite complex Hermitian matrices. -/
theorem goldenEquality (x : X.IsHermitian) (y : Y.IsHermitian) :
    Z (X + Y) = (exp ℝ X * exp ℝ Y).trace.re ↔ Commute X Y := by
  constructor
  · intro eq
    let A := exp ℝ ((2:ℝ)⁻¹ • X)
    let B := exp ℝ ((2:ℝ)⁻¹ • Y)
    have h : hsSquare (A*B-B*A) = 0 := by
      have b : Z (X+Y) + hsSquare (A*B-B*A) / 2 ≤ _ := goldenGap x y
      linarith only [b,eq,hsSquareNonneg (A*B-B*A)]
    have c : Commute A B := sub_eq_zero.mp (hsSquareZero.mp h)
    have d := commuteFromExp (hermScale x _) c
    have e := (commuteFromExp (hermScale y _) d.symm).symm
    have f := (e.smul_left (2:ℝ)).smul_right (2:ℝ)
    simpa [smul_smul] using f
  intro c
  rw [Z,NormedSpace.exp_add_of_commute c]

theorem goldenTraceIff (x : X.IsHermitian) (y : Y.IsHermitian) :
    (exp ℝ (X + Y)).trace = (exp ℝ X * exp ℝ Y).trace ↔ Commute X Y :=
  ⟨fun e => (goldenEquality x y).mp (congrArg Complex.re e),
    fun h => by rw [NormedSpace.exp_add_of_commute h]⟩

end SignalRead.Extension
