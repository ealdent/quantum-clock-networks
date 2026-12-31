import SignalInfo.Extension.GoldenProduct

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

variable {X Y : CMat E}

/-- The dyadic approximants start at the product of exponentials. -/
def splitTrace (X Y : CMat E) (k : ℕ) :=
  let m : ℕ := 2^k
  ((exp ℝ ((m:ℝ)⁻¹ • X) * exp ℝ ((m:ℝ)⁻¹ • Y)) ^ m).trace.re

omit [Fintype E] [DecidableEq E] in
theorem hermScale (x : X.IsHermitian) (t : ℝ) : (t • X).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,star_trivial,x.eq]

theorem splitSquare (X : CMat E) (k : ℕ) :
    (exp ℝ (((↑(2^(k+1):ℕ)):ℝ)⁻¹ • X))^2 = exp ℝ (((↑(2^k:ℕ)):ℝ)⁻¹ • X) := by
  push_cast
  rw [pow_succ' (2:ℝ) k,mul_inv,← smul_smul]
  simpa only [Nat.cast_ofNat] using expStep (((2:ℝ)^k)⁻¹ • X) (by decide : (2:ℕ) ≠ 0)

theorem splitDecreases (x : X.IsHermitian) (y : Y.IsHermitian) :
    Antitone (splitTrace X Y) := by
  apply antitone_nat_of_succ_le
  intro k
  have t := traceProductStep (dyadicBounds (E := E) k).1
    (expDef (hermScale x ((↑(2^(k+1):ℕ):ℝ)⁻¹))).isHermitian
    (expDef (hermScale y ((↑(2^(k+1):ℕ):ℝ)⁻¹))).isHermitian
  rw [splitSquare,splitSquare] at t
  exact t

theorem splitLimit (X Y : CMat E) : Tendsto (splitTrace X Y) atTop (𝓝 (Z (X+Y))) := by
  cases isEmpty_or_nonempty E with
  | inl e =>
    have z (A : CMat E) : A.trace = 0 := by simp [Matrix.trace]
    unfold splitTrace
    simpa only [Z,z] using
      (tendsto_const_nhds (x := (0:ℂ).re) (f := (atTop : Filter ℕ)))
  | inr e =>
    have h : Continuous (fun A : CMat E => A.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    exact (h.tendsto _).comp ((productLimit X Y).comp
      (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)))

theorem splitFirst (X Y : CMat E) : splitTrace X Y 0 = (exp ℝ X * exp ℝ Y).trace.re := by
  simp [splitTrace]

theorem splitDifference (x : X.IsHermitian) (y : Y.IsHermitian) :
    let A := exp ℝ ((2:ℝ)⁻¹ • X)
    let B := exp ℝ ((2:ℝ)⁻¹ • Y)
    hsSquare (A*B-B*A) = 2 * (splitTrace X Y 0 - splitTrace X Y 1) := by
  intro A B
  have a : A.IsHermitian := (expDef (hermScale x _)).isHermitian
  have b : B.IsHermitian := (expDef (hermScale y _)).isHermitian
  have d := dyadicSandwichTrace a b 1
  rw [pow_one,pow_one] at d
  have f : A^2 = exp ℝ X := by
    simpa only [Nat.cast_ofNat] using expStep X (by decide : (2:ℕ) ≠ 0)
  have g : B^2 = exp ℝ Y := by
    simpa only [Nat.cast_ofNat] using expStep Y (by decide : (2:ℕ) ≠ 0)
  have h : (A*B)ᴴ = B*A := by rw [conjTranspose_mul,a.eq,b.eq]
  have k : splitTrace X Y 1 = ((A*B)^2).trace.re := by simp [splitTrace,A,B]
  rw [← h,traceSkew,d,f,g,splitFirst,k]

/-- The first dyadic step gives a quantitative Golden--Thompson bound. -/
theorem goldenGap (x : X.IsHermitian) (y : Y.IsHermitian) :
    let A := exp ℝ ((2:ℝ)⁻¹ • X)
    let B := exp ℝ ((2:ℝ)⁻¹ • Y)
    Z (X+Y) + hsSquare (A*B-B*A)/2 ≤ (exp ℝ X * exp ℝ Y).trace.re := by
  intro A B
  have h := le_of_tendsto (splitLimit X Y)
    ((eventually_ge_atTop 1).mono fun _ k => splitDecreases x y k)
  have d := splitDifference x y
  rw [splitFirst] at d
  dsimp only at d
  unfold A B
  linarith only [h,d]

theorem goldenThompson (x : X.IsHermitian) (y : Y.IsHermitian) :
    Z (X+Y) ≤ (exp ℝ X * exp ℝ Y).trace.re :=
  (le_add_of_nonneg_right (div_nonneg (hsSquareNonneg _) (by norm_num : (0:ℝ) ≤ 2))).trans (goldenGap x y)

end SignalRead.Extension
