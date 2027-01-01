import ClockFlow.MirrorEquality
import ClockFlow.PhaseDiskClock

/-! Perfect individual fits fix the whole visible state for the product. For opposite orders the calibrated test rejects with certainty. -/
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
open Unseen (block)
open Tag (lift)
open Answer (dot)
open PhaseLaw (through reject)

omit [DecidableEq L] [Fintype L] in
theorem predicts (s : S.IsHermitian) (a : copies U C S) (b : copies V E S) (K T : L → Operator I) :
    rival K T (C*E) S=archive (through K T (V*U)) (forget S) :=
  copy_output s (reverse a b) K T

theorem maximal (r : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (h : (U+V)*R=0) : weight ((U-V)*CFC.sqrt R)/4=1 := by
  have e : (U+V)*CFC.sqrt R=0 := by rw [Repeat.gram_kernel,Repeat.root_gram r.1.nonneg,h]
  rw [Matrix.add_mul,add_eq_zero_iff_eq_neg'] at e
  have t : (U-V)*CFC.sqrt R=(2:ℂ) • (U*CFC.sqrt R) := by
    rw [Matrix.sub_mul,e,sub_neg_eq_add]
    simp [two_smul]
  have w : weight (CFC.sqrt R)=1 := Coherence.gram_weight (by rwa [Repeat.root_gram r.1.nonneg])
  rw [t,Tag.weight_scale,Repeat.unchanged_weight u,w]
  norm_num [Complex.normSq_apply]

omit [DecidableEq L] in
theorem certain (r : GroundRelation.density R) (s : 0≤S) (h : forget S=R)
    (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (v : V ∈ unitary (Operator I)) (n : (U*V+V*U)*R=0)
    (a : error U C S=0) (b : error V E S=0) :
    dot (rival K T (C*E) S) (reject K T (U*V))=1 := by
  have p := (unitary _).mul_mem u v
  rw [predicts (nonneg_iff_posSemidef.mp s).isHermitian ((perfect s).mp a) ((perfect s).mp b),
    h,PhaseLaw.score k t p r.1.nonneg,maximal r p n]

open Shifts
open PhaseLaw (Pair swapLevels)

omit [DecidableEq L] in
theorem clock {S : Operator (Pair × J)} (s : 0≤S) (h : forget S=Shifts.mixture)
    {K T : L → Operator Pair} (k : complete K) (t : complete T)
    (a : error first C S=0) (b : error swapLevels E S=0) :
    dot (rival K T (C*E) S) (reject K T (first*swapLevels))=1 ∧
    dot (archive (through K T (first*swapLevels)) Shifts.mixture) (reject K T (first*swapLevels))=0 :=
  ⟨certain mix_density s h k t first_allowed.1 (PhaseLaw.allowed false).1
    PhaseDisk.opposite a b,
   PhaseLaw.zero k t ((unitary _).mul_mem first_allowed.1 (PhaseLaw.allowed false).1)
    mix_density.1.nonneg⟩

end ClockFlow.MirrorOrder
