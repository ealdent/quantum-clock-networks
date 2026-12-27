import ClockFlow.MirrorTriangle

/-! Lift an equality from the occupied part of a marginal to any joint source, including mixed sources. -/
noncomputable section
namespace ClockFlow.MirrorRegion
open Matrix Finset Conserving
open Order (archive)
open Tag (weight complete balance ket)
open Recall (pairing symmetric diagonal_pair scaled difference sub_value sum_value)
open MirrorOrder (here error rival)
open Separated (remote)
open Unseen (forget)
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B X Y M N P : Operator I} {C E : Operator J}
  {p q r a b c : ℝ}

open MirrorOrder (adj right left local_mul remote_mul local_unit)

theorem zero_lift (s : 0≤S) (h : X*forget S=0) : here J X*S=0 := by
  have g : trace (here J X*S*(here J X)ᴴ)=0 := by
    rw [← Unseen.trace_forget,adj,right,left,h,Matrix.zero_mul,trace_zero]
  have b : trace ((here J X-0)*S*(here J X-0)ᴴ)=0 := by simpa using g
  simpa only [Matrix.zero_mul] using Commands.agrees s b

theorem lifted (s : 0≤S) (h : (U*V+V*U)*forget S=0) :
    (here J U*here J V+here J V*here J U)*CFC.sqrt S=0 := by
  have e : here J (U*V+V*U)=here J (U*V)+here J (V*U) := by
    ext i j : 1
    simp [here,kroneckerMap_apply,add_mul]
  rw [Repeat.gram_kernel,Repeat.root_gram s,local_mul,local_mul,← e]
  exact zero_lift s h

theorem remote_unit (I : Type*) [Fintype I] [DecidableEq I] (c : C ∈ unitary (Operator J)) :
    remote I C ∈ unitary (Operator (I × J)) := by
  have g : (remote I C)ᴴ=remote I Cᴴ := by
    rw [remote,conjTranspose_kronecker,conjTranspose_one]; rfl
  apply unitary.mem_iff.mpr
  change (remote I C)ᴴ*remote I C=1 ∧ remote I C*(remote I C)ᴴ=1
  rw [g,remote_mul,remote_mul,before c,after c,remote,one_kronecker_one]
  exact ⟨rfl,rfl⟩

theorem normalized (r : GroundRelation.density R) : weight (CFC.sqrt R)=1 :=
  Coherence.gram_weight (by rwa [Repeat.root_gram r.1.nonneg])

theorem bound (s : GroundRelation.density S)
    (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (c : C ∈ unitary (Operator J)) (e : E ∈ unitary (Operator J))
    (n : (U*V+V*U)*forget S=0) :
    region (bias (error U C S)) (bias (error V E S)) (bias (error (U*V) (C*E) S)) ∧
    3/4≤error U C S+error V E S+error (U*V) (C*E) S := by
  have h := edges (normalized s) (local_unit J u) (local_unit J v) (remote_unit I c)
    (remote_unit I e) (MirrorOrder.separate V C) (lifted s.1.nonneg n)
  rw [local_mul,remote_mul] at h
  refine ⟨h.1,?_⟩
  have x := (Tag.weight_nonneg _).trans_eq h.2.symm
  unfold loss at x
  unfold error
  linarith

end ClockFlow.MirrorRegion
