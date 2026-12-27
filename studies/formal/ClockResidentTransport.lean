import Formal.ClockResidentWitness

/-! Fix even the energy operator and the entire second notebook.
A symmetry can transport the additional register consistently with its
local record rule. Only an independent assumption that the register
must stay frozen would disallow this possibility. -/
noncomputable section
namespace ClockNetwork.Resident.Law
open StillGround Finset
variable {D L I : Type} (A : Law D L) (log : D → Cube I)

theorem compose_shift (x y z : D) (r : Cube I) :
    shift log y z (shift log x y r) = shift log x z r := by
  funext j
  simp only [shift]
  cases log x j <;> cases log y j <;> cases log z j <;> cases r j <;> rfl

def accompany (U : D ≃ D) : (D × Cube I) ≃ (D × Cube I) where
  toFun z := (U z.1,shift log z.1 (U z.1) z.2)
  invFun z := (U.symm z.1,shift log z.1 (U.symm z.1) z.2)
  left_inv := by
    intro z
    simp only [Equiv.symm_apply_apply,compose_shift]
    refine Prod.ext rfl ?_
    funext i
    simp [shift]
  right_inv := by
    intro z
    simp only [Equiv.apply_symm_apply,compose_shift]
    refine Prod.ext rfl ?_
    funext i
    simp [shift]

variable [Fintype I]

theorem record_invariant (U : D ≃ D) (f : D → ℂ) (h : f ∘ U = f) :
    recorded log f ∘ accompany log U = recorded log f := by
  funext z
  have v : f (U z.1) = f z.1 := congrFun h _
  have eq : log (U z.1) = shift log z.1 (U z.1) z.2 ↔ log z.1 = z.2 :=
    eq_comm.trans ((shift_ok _ _ _ _).trans eq_comm)
  simp only [recorded,accompany,Function.comp_apply,Equiv.coe_fn_mk,eq,v]

theorem keep_cost (U : D ≃ D) (c : ∀ x, A.cost (U x) = A.cost x) (z : D × Cube I) :
    (A.withLog log).cost (accompany log U z) = (A.withLog log).cost z := by
  simp only [withLog,accompany,Equiv.coe_fn_mk,c]
  congr 2
  apply filter_congr
  intro j _
  simp only [shift]
  cases z.2 j <;> cases log z.1 j <;> cases log (U z.1) j <;> decide

theorem keep_move (U : D ≃ D) (S : L ≃ L)
    (t : ∀ i x, A.move (S i) (U x) = U (A.move i x)) (i : L) (z : D × Cube I) :
    (A.withLog log).move (S i) (accompany log U z) =
    accompany log U ((A.withLog log).move i z) := by
  simp only [withLog,accompany,Equiv.coe_fn_mk,t,compose_shift]

theorem commute [Fintype L] (U : D ≃ D) (S : L ≃ L) (c : ∀ x, A.cost (U x) = A.cost x)
    (t : ∀ i x, A.move (S i) (U x) = U (A.move i x)) (f : D × Cube I → ℂ) :
    (A.withLog log).H (f ∘ accompany log U) = (A.withLog log).H f ∘ accompany log U := by
  funext z
  simp only [Law.H,Law.P,Function.comp_apply,keep_cost A log U c]
  congr 1
  rw [← Equiv.sum_comp S (fun p =>
    (f (accompany log U z) - f ((A.withLog log).move p (accompany log U z)))/2)]
  simp only [keep_move A log U S t]

end ClockNetwork.Resident.Law

namespace ClockNetwork.Resident.Ring.Trace
open StillGround
variable {n : ℕ} {I : Type} [Fintype I]

theorem with_evidence (h : 2 ≤ n) (log : Point n → Cube I) :
    let S := Law.accompany log (along plain turn)
    let H := ((law plain h).withLog log).H
    (∀ c, Law.recorded log (ray plain c) ∘ S = Law.recorded log (ray plain c)) ∧
    (∀ f, H (f ∘ S) = H f ∘ S) ∧
    (∀ c, Law.recorded log (ray plain c) ∘ S.symm = Law.recorded log (ray plain c)) ∧
    (∀ f, H (f ∘ S.symm) = H f ∘ S.symm) := by
  intro S H
  have eq (f) : H (f ∘ S) = H f ∘ S :=
    Law.commute _ log _ indexMap (same_cost plain h) (local_symmetry plain h) f
  refine ⟨fun c => Law.record_invariant _ _ _ ((compatible plain h).2.1.2 c),eq,
    fun c => Law.record_invariant log (along plain turn.symm) _
      ((compatible plain h).2.2.2 c),?_⟩
  intro f
  funext z
  have t := congrFun (eq (f ∘ S.symm)) (S.symm z)
  rw [Function.comp_assoc,Equiv.symm_comp_self] at t
  simpa only [Function.comp_id,Function.comp_apply,Equiv.apply_symm_apply] using t.symm

end ClockNetwork.Resident.Ring.Trace
