import Formal.ClockInterveneParallel

/-! Reindex the physical degrees of freedom and outcome registers. The weights are unchanged and the energy sectors move with the labels. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {I O U : Type}
def conserving [Fintype O] (H : A → ℝ) (T : Detector A O) :=
  ∀ v, Invariant H (T.E v)

def port (e : A ≃ B) (ρ : Table B) : Table A :=
  fun i j => ρ (e i) (e j)

variable [Fintype O] [Fintype U]

def relabel (e : A ≃ B) (o : O ≃ U) (T : Detector B U) : Detector A O where
  E v := port e (T.E (o v))
  pos v := lift_pos (T.pos _) e
  full := by
    funext x y
    simp only [sum_apply,port]
    rw [Fintype.sum_equiv o _ (fun v => T.E v (e x) (e y)) (fun _ => rfl),complete]
    simp [diagOne]

theorem relabel_fixed {H : A → ℝ} {G : B → ℝ} {T : Detector B U} (e : A ≃ B)
    (o : O ≃ U) (s : conserving G T) (p : ∀ x, H x = G (e x)) :
    conserving H (relabel e o T) := by
  intro v x y h
  rw [p,p] at h
  exact s (o v) (e x) (e y) h

variable [Fintype A] [Fintype B]

theorem relabel_read (e : A ≃ B) (o : O ≃ U) (T : Detector B U) (ρ : Table A) (v : O) :
    (relabel e o T).output ρ v = T.output (port e.symm ρ) (o v) := by
  apply congrArg Complex.re
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  simp only [relabel,port,Equiv.symm_apply_apply]

variable [Fintype I] [DecidableEq I]

omit [Fintype A] in
theorem parallel_fixed {H : A → ℝ} {T : I → Detector A O} (s : ∀ i, conserving H (T i)) :
    conserving (energySum I H) (parallel T) := by
  intro v x y h
  have a : ∃ i, H (x i) ≠ H (y i) := by
    by_contra! n
    exact h (sum_congr rfl fun i _ => n i)
  obtain ⟨i,e⟩ := a
  exact prod_eq_zero (mem_univ i) (s i (v i) _ _ e)

def regroup (I A B : Type) : ((I → A) × (I → B)) ≃ (I → A × B) :=
  (Equiv.arrowProdEquivProdArrow I (fun _ => A) (fun _ => B)).symm

omit [Fintype A] [Fintype B] [DecidableEq I] in
theorem sum_rule (P Q : A → ℝ) (F : B → ℝ) (x : (I → A) × (I → B)) :
    sumLaw (energySum I P + energySum I Q) (energySum I F) x =
    energySum I (sumLaw (P + Q) F) (regroup I A B x) := by
  simp [regroup,energySum,sumLaw,sum_add_distrib]
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
