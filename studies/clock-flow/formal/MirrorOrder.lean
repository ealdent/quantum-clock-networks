import ClockFlow.MirrorExact

/-! Composition is forced to reverse. Equal action on all visible records with an idle reference already suffices. -/
noncomputable section
namespace ClockFlow.MirrorOrder
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight balance ket)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B : Operator I} {C E : Operator J}
  {F : G → Operator I} {Z : G → Operator J}

theorem reverse (h : copies U C S) (k : copies V E S) :
    copies (V*U) (C*E) S := by
  unfold copies at *
  rw [← remote_mul,Matrix.mul_assoc,k,← Matrix.mul_assoc,← (separate V C).eq,
    Matrix.mul_assoc,h,← Matrix.mul_assoc,local_mul]

theorem adjoint (s : S.IsHermitian) (h : copies U C S) :
    S*(remote I C)ᴴ=S*(here J U)ᴴ := by
  have t := congrArg Matrix.conjTranspose (show remote I C*S=here J U*S from h)
  rwa [conjTranspose_mul,conjTranspose_mul,s.eq] at t

theorem cross (s : S.IsHermitian) (h : copies U C S) (k : copies V E S) :
    forget (remote I C*S*(remote I E)ᴴ)=U*forget S*Vᴴ := by
  rw [show remote I C*S=here J U*S from h,Matrix.mul_assoc,adjoint s k,← Matrix.mul_assoc,
    adj,right,left]

theorem preserves (s : S.IsHermitian) (u : U ∈ unitary (Operator I))
    (c : C ∈ unitary (Operator J)) (h : copies U C S) : Commute U (forget S) := by
  have e := cross s h h
  rw [Matrix.mul_assoc,Separated.slide,Matrix.mul_assoc,remote,
    conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,before c,
    one_kronecker_one,Matrix.mul_one] at e
  have t := congrArg (· * U) e.symm
  dsimp only at t
  rw [Matrix.mul_assoc _ Uᴴ,before u,Matrix.mul_one] at t
  exact t

theorem iff_swapped (h : copies U C S) (k : copies V E S)
    (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (c : C ∈ unitary (Operator J)) (e : E ∈ unitary (Operator J)) (s : 0≤S) :
    copies (U*V) (C*E) S ↔ U*V*forget S=V*U*forget S := by
  have t := visible_of (reverse h k)
  unfold visible at t
  refine ⟨fun z => ?_,fun z => ?_⟩
  · have y := visible_of z
    unfold visible at y
    exact y.symm.trans t
  exact force s ((unitary _).mul_mem u v) ((unitary _).mul_mem c e) (t.trans z.symm)

end ClockFlow.MirrorOrder
