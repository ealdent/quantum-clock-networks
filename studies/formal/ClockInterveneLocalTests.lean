import Formal.ClockInterveneEntryTest
import Formal.ClockInterveneOutsidePrice

/-! Build local conserving signs with a calibrated phase inside a degenerate sector. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

variable {L R : Type}
open scoped Classical

/-- Either outcome counts. The signed observable is the difference of
the two effects. Outside the chosen levels the local result is fair. -/
def reply (A : Table L) (b : Bool) : Table L :=
  fun i j => (diagOne i j + sgn b * A i j)/2

structure Available (H : L → ℝ) (A : Table L) : Prop where
  respects : Invariant H A
  pos : ∀ b, Positive (reply A b)

theorem lawful {H : L → ℝ} {A : Table L} (a : Available H A) (b : Bool) :
    Invariant H (reply A b) := by
  intro i j h
  have z : i ≠ j := fun e => h (by rw [e])
  simp [reply,a.respects i j h,diagOne,z]

theorem half_pos {T : Table L} (k : Positive T) :
    Positive (fun i j => T i j / 2) := by
  obtain ⟨J,f,v,h⟩ := k
  refine ⟨J,f,fun i j => scale * v i j,?_⟩
  intro i j
  simp only [h,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [map_mul,scale_real,mul_mul_mul_comm scale,scale_sq]
  ring

theorem single_available [Fintype L] (H : L → ℝ) (p : L) :
    Available H (diagAt p) := by
  constructor
  · intro i j e
    simp only [diagAt]
    split <;> grind
  intro b
  apply half_pos
  change Positive (fun i j => diagOne i j + sgn b * diagAt p i j)
  cases b
  · have eq : (fun i j => diagOne i j + sgn false * diagAt p i j) = diagOne + diagAt p := by
      funext i j
      simp [sgn]
    have w : Positive (diagOne (X := L)) := by
      refine ⟨L,inferInstance,diagOne,?_⟩
      intro i j
      simp [diagOne]
    rw [eq]
    exact plus_pos w (diagAt_pos p)
  have eq : (fun i j => diagOne i j + sgn true * diagAt p i j) = rest p p := by
    funext i j
    simp [sgn,diagOne,diagAt,rest]
    split_ifs <;> simp_all
  rw [eq]
  exact rest_pos _ _

/-- Select the complex quadrature of a transition inside a local
degenerate energy sector. -/
def probe (p q : L) (z : ℂ) : Table L :=
  fun i j => z * offsetAt p q i j + conj z * offsetAt q p i j

theorem probe_available [Fintype L] {H : L → ℝ} {p q : L} (e : H p = H q)
    (ne : p ≠ q) {z : ℂ} (k : ‖z‖ = 1) : Available H (probe p q z) := by
  constructor
  · intro i j g
    have a : ¬ (i = p ∧ j = q) := by rintro ⟨rfl,rfl⟩; contradiction
    have b : ¬ (i = q ∧ j = p) := by rintro ⟨rfl,rfl⟩; exact g e.symm
    simp [probe,offsetAt,a,b]
  intro b
  apply half_pos
  have d (i j : L) : diagOne i j = diagAt p i j + diagAt q i j + rest p q i j := by
    by_cases g : i = j
    · subst j
      by_cases a : i = p <;> by_cases b : i = q <;> simp_all [diagOne,diagAt,rest]
    have m (x : L) : ¬(i = x ∧ j = x) := by grind
    simp [diagOne,diagAt,rest,g,m]
  have w : (fun i j => diagOne i j + sgn b * probe p q z i j) =
      block p q (sgn b * z) + rest p q := by
    funext i j
    rw [d]
    cases b <;> simp [probe,block,sgn,k] <;> ring
  rw [w]
  exact plus_pos (block_pos ne _) (rest_pos _ _)


def reports (A : Table L) (B : Table R) : Pulse.Report (L × R) :=
  fun r s => tensor (reply A r) (reply B s)

theorem joint_report {A : Table L} {B : Table R} {H : L → ℝ} {K : R → ℝ}
    (a : Available H A) (b : Available K B) :
    Pulse.Complete (reports A B) := by
  refine ⟨fun r s => times_pos (lift_pos (a.pos r) Prod.fst) (lift_pos (b.pos s) Prod.snd),?_⟩
  funext i j
  have d : diagOne i j = diagOne i.1 j.1 * diagOne i.2 j.2 := by
    simp [diagOne,Prod.ext_iff,ite_and]; split_ifs <;> rfl
  simp only [Pulse.aligned,reports,tensor,withProgram,Pi.add_apply,reply,sgn,Bool.false_eq_true,if_false,if_true]
  rw [d]
  ring

def agree [Fintype L] [Fintype R] (ρ : Table (L × R)) (A : Table L) (B : Table R) :=
  (weight ρ (Pulse.aligned (reports A B))).re

theorem chance [Fintype L] [Fintype R] {ρ : Table (L × R)} (s : State ρ)
    (A : Table L) (B : Table R) :
    agree ρ A B = (1 + (weight ρ (tensor A B)).re)/2 := by
  have d : weight ρ diagOne = 1 := by simpa [weight,diagOne,total] using s.one
  have q : 2 * weight ρ (Pulse.aligned (reports A B)) =
      weight ρ diagOne + weight ρ (tensor A B) := by
    simp only [weight,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have k : diagOne j i = diagOne j.1 i.1 * diagOne j.2 i.2 := by
      simp [diagOne,Prod.ext_iff,ite_and]; split_ifs <;> rfl
    rw [k]
    simp only [Pulse.aligned,reports,tensor,withProgram,Pi.add_apply,reply,sgn,Bool.false_eq_true,if_false,if_true]
    ring
  rw [d] at q
  have a := congrArg Complex.re q
  norm_num [mul_re] at a
  unfold agree
  linarith

end ClockNetwork.Intervene.Visibility
