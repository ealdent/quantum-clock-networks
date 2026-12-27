import ClockFlow.OrderPointer

/-! An exact criterion for completing a prescribed first branch.
No rank or invertibility assumption and no extra outcome when a neutral
pointer label is available. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}
variable {E : D → Operator I} {C : D → L → Operator I} {p : L}
  {V : Operator (I × L)}

def realizes (p : L) (C : D → L → Operator I) (X : Operator I) (K : L → Operator I) :=
  ∃ V, legal C V ∧ ∀ l, branches p V l*X=K l

theorem realizes.gram_eq (r : realizes p C X K) : gram K=Xᴴ*X := by
  obtain ⟨V,v,m⟩ := r
  rw [← ready_gram p]
  exact preserves_gram v.1 ((act p V X).trans (congrArg stack (funext m)))

theorem factor (z : ∀ i, C i p=E i) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ i l, (C i l).IsHermitian) (k : preserves E C K)
    (x : ∀ i, Commute X (E i)) :
    realizes p C X K ↔ gram K=Xᴴ*X := by
  refine ⟨realizes.gram_eq,fun r => ?_⟩
  obtain ⟨V,v,m⟩ := same_charge (ready_preserves z x) k h c
    ((ready_gram p X).trans r.symm)
  rw [act] at m
  exact ⟨_,v,congrFun (congrArg takeRow m)⟩

theorem fresh (z : ∀ i, C i p=E i) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ i l, (C i l).IsHermitian) (k : preserves E C K) (r : complete K) :
    ∃ V, legal C V ∧ branches p V=K := by
  obtain ⟨V,v,m⟩ := (factor z h c k (fun _ => Commute.one_left _)).mpr
    (by rw [conjTranspose_one,Matrix.one_mul]; exact r)
  exact ⟨V,v,funext fun l => by simpa using m l⟩

omit [DecidableEq L] in
theorem root_square (K : L → Operator I) :
    (CFC.sqrt (gram K))ᴴ * CFC.sqrt (gram K) = gram K := by
  have h : (CFC.sqrt (gram K))ᴴ=CFC.sqrt (gram K) :=
    IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  rw [h,CFC.sqrt_mul_sqrt_self _ (gram_pos K)]

omit [DecidableEq L] in
theorem root_commutes (k : preserves E C K) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ i l, (C i l).IsHermitian) (i : D) :
    Commute (CFC.sqrt (gram K)) (E i) :=
  sqrt_commutes (nonneg_iff_posSemidef.mp (gram_pos K)) (k.total h c i)

end ClockFlow.Order
