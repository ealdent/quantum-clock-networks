import ClockFlow.RelativeMixer

/-! An independent definite-level bit suffices for deterministic
preparation of a relative blank by a joint conserving coupling. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

theorem mix_blank (h : Images X Y) : mix X Y * X = root • (X+Y) := by
  have k : (side X+side Y)*X=X := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,(both_ok h).1.eq] using
      congrArg Matrix.conjTranspose (on_side h)
  rw [mix,Matrix.add_mul,Matrix.smul_mul,(core_legs h).1,spare,Matrix.sub_mul,Matrix.one_mul,
    k,sub_self,add_zero]

omit [DecidableEq J] [DecidableEq I] in
theorem transmit {S T : Matrix J I ℂ} {U : Obs J}
    (h : U*S=T) (M : Obs I) : U * onlySide S M * Uᴴ = onlySide T M := by
  rw [onlySide,onlySide,← h,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem mix_encode (h : Images X Y) (M : Obs I) :
    mix X Y * onlySide X M * (mix X Y)ᴴ = embed X Y M := by
  rw [transmit (mix_blank h),onlySide,conjTranspose_smul,root_real,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,root_sq,embed]

theorem mix_decode (h : Images X Y) (M : Obs I) :
    mix X Y * embed X Y M * (mix X Y)ᴴ = onlySide X M := by
  have k : mix X Y * mix X Y = 1 := by
    simpa only [mix_adj] using (mix_reversible h).1
  rw [← mix_encode h,mix_adj,← Matrix.mul_assoc,← Matrix.mul_assoc,k,Matrix.one_mul,
    Matrix.mul_assoc,k,Matrix.mul_one]

theorem retain (g : legal G) (U A : Obs J) :
    extend (mark G) U * onlySide (mark G) A * (extend (mark G) U)ᴴ =
    onlySide (mark G) (U*A*Uᴴ) := by
  rw [transmit (extend_apply (marked_iso g) U),onlySide,onlySide,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem prepare (h : Images X Y) :
    let G := plane X Y
    let V := extend (mark G) (mix X Y)
    Reversible V ∧ balanceCharge G * V = V * balanceCharge G ∧
    ∀ M : Obs I, V * onlySide (mark G) (embed X Y M) * Vᴴ =
      onlySide (mark G) (onlySide X M) := by
  have g := plane_legal h
  refine ⟨extend_unitary (marked_iso g) (mix_reversible h),
    conserve_extension (charge_herm g.1) (charge_fixed g) _,fun M => ?_⟩
  rw [retain g,mix_decode h]

theorem perform (h : Images X Y) :
    let G := plane X Y
    let V := extend (mark G) (flipSide G)
    Reversible V ∧ balanceCharge G * V = V * balanceCharge G ∧
    ∀ M : Obs I, V * onlySide (mark G) (onlySide X M) * Vᴴ =
      onlySide (mark G) (onlySide Y M) := by
  have g := plane_legal h
  have a : flipSide (plane X Y) * X = Y := recover h
  refine ⟨extend_unitary (marked_iso g) (invertible _ g),
    conserve_extension (charge_herm g.1) (charge_fixed g) _,fun M => ?_⟩
  rw [retain g,transmit a]

end ClockFlow.RelativeCode
