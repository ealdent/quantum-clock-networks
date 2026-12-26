import ClockFlow.GroundSelect

/-! Conserving effects cannot distinguish the two sides of one
encoded input. This holds for coherent inputs as well. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {W G E : Obs J} {M : Obs I}

omit [DecidableEq I] [DecidableEq J] in
theorem from_input (X : Matrix J I ℂ) (M : Obs I) (E : Obs J) :
    trace (E * onlySide X M) = trace (Xᴴ*E*X*M) := by
  rw [onlySide,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]

theorem flip_invariant (g : legal G) (c : G*E=E*G) :
    (flipSide G)ᴴ * E * flipSide G = E := by
  have e : flipSide G * E = E * flipSide G := by
    rw [flipSide,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.mul_smul,c]
  rw [self_flip g.1,e,Matrix.mul_assoc,flip_twice g,Matrix.mul_one]

theorem indistinguishable (h : Images X Y) (c : plane X Y * E = E * plane X Y) :
    Xᴴ * E * X = Yᴴ * E * Y := by
  conv_rhs => rw [← recover h,partner,conjTranspose_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc E,← Matrix.mul_assoc (flipSide (plane X Y))ᴴ,
    ← Matrix.mul_assoc _ E (flipSide (plane X Y)),flip_invariant (plane_legal h) c,
    ← Matrix.mul_assoc]

theorem matched (h : Images X Y) (c : plane X Y * E = E * plane X Y) (M : Obs I) :
    avg (onlySide X M) E = avg (onlySide Y M) E := by
  rw [avg,avg,from_input,from_input,indistinguishable h c]

omit [DecidableEq J] in
theorem sided (h : Images X Y) (d : density M) :
    avg (onlySide X M) (side X) = 1 ∧ avg (onlySide Y M) (side X) = 0 := by
  constructor
  · rw [avg,(supported (side_ok h.left) (projected h.left M)).1,
      (side_density h.left d).2,Complex.one_re]
  rw [avg,from_input,side,← Matrix.mul_assoc,h.other,Matrix.zero_mul,Matrix.zero_mul,
    Matrix.zero_mul,trace_zero,Complex.zero_re]

theorem one_half (h : Images X Y) (c : plane X Y * E = E * plane X Y) (d : density M)
    {ε : ℝ} (k : ∀ W, density W → |avg W E - avg W (side X)| ≤ ε) : 1/2 ≤ ε := by
  have a := k _ (side_density h.left d)
  have b := k _ (side_density h.right d)
  rw [(sided h d).1,matched h c] at a
  rw [(sided h d).2] at b
  linarith [(abs_le.mp a).1,(abs_le.mp b).2]

theorem coin (d : density W) (s : legal G) : |avg W ((1/2:ℂ) • 1) - avg W G| ≤ 1/2 := by
  have e : avg W ((1/2:ℂ) • 1) = 1/2 := by
    simpa [avg_id d] using avg_scale W 1 (1/2)
  rw [e,abs_le]
  constructor <;> linarith [avg_le d s,avg_nonneg d s]

end ClockFlow.GroundRelation
