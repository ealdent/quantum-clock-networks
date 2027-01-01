import ClockFlow.RelativeVisibility

/-! No reference phase is needed for the initial product state.
Each choice then defines a conserving preparation, exchange and test. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

theorem same_start (g : legal G) (p : carriedBy G W) {z : ℂ} (b : conj z*z=1) :
    onlySide (frame G z) W = onlySide (mark G) W := by
  have e := supported g p
  have k : spin G z * W = z • W := by
    rw [spin,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,e.1]
    module
  have w : W * (spin G z)ᴴ = conj z • W := by
    rw [phase_adj g.1,spin,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,e.2]
    module
  have r : onlySide (spin G z) W = W := by
    rw [onlySide,k,Matrix.smul_mul,w,smul_smul,mul_comm,b,one_smul]
  rw [frame,← together,r]

theorem framed_action (g : legal G) {z : ℂ} (b : conj z*z=1) (A : Obs J) (h : Reversible A) :
    let T := frame G z
    let U := extend T A
    Reversible U ∧ balanceCharge G*U = U*balanceCharge G ∧
      ∀ M, U * onlySide T M * Uᴴ = onlySide T (A*M*Aᴴ) := by
  have k := frame_iso g b
  refine ⟨extend_unitary k h,conserve_extension (charge_herm g.1) (all_charges g z) _,fun M => ?_⟩
  rw [transmit (extend_apply k A),onlySide,onlySide,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem settings (h : Images X Y) {z : ℂ} (b : conj z*z=1) :
    let G := plane X Y
    let T := frame G z
    let E := onlySide T (side X)
    let U := extend T (mix X Y)
    let V := extend T (flipSide G)
    let H := balanceCharge G
    legal E ∧ H*E=E*H ∧ Reversible U ∧ H*U=U*H ∧ Reversible V ∧ H*V=V*H ∧
    ∀ M : Obs I, let W := onlySide T (onlySide X M)
      U * onlySide (mark G) (embed X Y M) * Uᴴ = W ∧
      V * W * Vᴴ = onlySide T (onlySide Y M) := by
  have g := plane_legal h
  have a := framed_action g b _ (mix_reversible h)
  have c := framed_action g b _ (invertible _ g)
  have k := side_ok h.left
  refine ⟨⟨?_,?_⟩,conserve (charge_herm g.1) (all_charges g z) _,a.1,a.2.1,c.1,c.2.1,?_⟩
  · rw [IsHermitian,embed_adj,k.1.eq]
  · rw [product (frame_iso g b),k.2]
  intro M
  have v : flipSide (plane X Y) * X = Y := recover h
  constructor
  · rw [← same_start g (embedded h M) b,a.2.2,mix_decode h]
  rw [c.2.2,transmit v]

end ClockFlow.RelativeCode
