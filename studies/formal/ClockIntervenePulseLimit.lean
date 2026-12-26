import Formal.ClockInterveneSwitched

/-! The complete answer test and both sharp error thresholds.
The benchmark and the attaining stationary input can use the very
same energy-conserving delivery channel. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

namespace Pulse
variable {X Y M F D : Type}

/-- On the benchmark branch pass on the fresh meter pair and discard
the two memory links. This makes sense for every nonempty link spectrum. -/
def pass {B : Type} : Send (M × B) B M := fun i b k => diagOne i.1 k * diagOne i.2 b

theorem pass_energy {B : Type} (E : M → ℝ) (L : B → ℝ) :
    Conserves (sumLaw E L) L E pass := by
  rintro ⟨x,y⟩ b k h
  by_cases e : x = k ∧ y = b
  · rcases e with ⟨rfl,rfl⟩
    exact add_comm _ _
  simp only [not_and] at e
  by_cases q : x = k
  · simp [pass,diagOne,e q] at h
  simp [pass,diagOne,q] at h

theorem pass_iso {B : Type} [Fintype B] [Fintype M] : Isometry (pass (B := B) (M := M)) := by
  classical
  rintro ⟨x,y⟩ ⟨x',y'⟩
  simp [pass,diagOne,ite_mul,mul_ite]
  split_ifs <;> simp_all

theorem dispense {A B : Type} [Fintype B] [Fintype M] (ρ : Table (A × M)) (τ : Table B) :
    emit (load ρ τ) pass = tensor (left ρ) τ := by
  classical
  funext i j
  simp only [emit,load,pass,Fintype.sum_prod_type (α₁ := M)]
  simp [diagOne,apply_ite (starRingEnd ℂ),tensor,withProgram,left,sum_mul,mul_ite,
    sum_ite_irrel]

variable [Fintype X] [Fintype Y] [Fintype F] [Fintype D]

omit [Fintype F] [Fintype D] in
theorem output (E : X → ℝ) (G : Y → ℝ)
    {σ : Table Pair} {μ : Table (X × Y)} (s : State σ) (m : State μ)
    (τ : Table Pair) (a b : Bool) :
    deliver E G (tensor σ μ) τ pass a b = tensor σ τ := by
  have z : left (kick (links E G a b) (tensor σ μ)) = left (tensor σ μ) := by
    funext x y
    unfold left
    refine sum_congr rfl fun n _ => ?_
    change links E G a b (x,n) * conj (links E G a b (x,n)) * _ = _
    rw [links_unit,one_mul]
  rw [deliver,dispense,z,(marginals s m).1]

/-- TV distance from the target, for all four pairs of private bits. -/
def meanError (out : Bool → Bool → Table Box) :=
  (∑ a, ∑ b, radius target (out a b) a b) / 4

theorem limits {out : Bool → Bool → Table Box} (s : ∀ a b, State (out a b))
    (h : set true true (out true true) = set false false (out false false)) :
    (∀ ε, (∀ a b, radius target (out a b) a b ≤ ε) → 1/4 ≤ ε) ∧ 1/8 ≤ meanError out := by
  have m (a b : Bool) := event_to_table target (out a b) target_optimal.1 (s a b) a b
  have l := m false false
  have r := m true true
  rw [target_table] at l r
  norm_num only [if_true,if_false,Bool.false_eq_true] at l r
  rw [h] at r
  constructor
  · exact fun ε fit => diagonal_floor rfl (l.trans (fit _ _)) (r.trans (fit _ _))
  simp only [meanError,Fintype.sum_bool]
  linarith [(abs_le.mp l).2,(abs_le.mp r).1,(abs_nonneg _).trans (m false true),
    (abs_nonneg _).trans (m true false)]

theorem switch_test {E : X → ℝ} {G : Y → ℝ}
    {ρ : Table (Pair × X × Y)} (s : State ρ) (p : Invariant (sumLaw energy (sumLaw E G)) ρ)
    {τ : Table F} (u : State τ) {V : Send ((X × Y) × F) Pair D} (v : Isometry V) :
    let out := deliver E G ρ τ V
    (∀ ε, (∀ a b, radius target (out a b) a b ≤ ε) → 1/4 ≤ ε) ∧ 1/8 ≤ meanError out :=
  limits (physical E G s u v) (equal_outputs p τ V)

omit [Fintype F] [Fintype D] in
/-- A real experiment under the same restrictions, and a stationary
one attaining both errors. No memory spectrum is excluded. -/
theorem attained {E : X → ℝ} {G : Y → ℝ}
    {μ : Table (X × Y)} (m : State μ) (h : Invariant (sumLaw E G) μ) :
    let good := deliver E G (tensor (pairDM false false) μ) (pairDM false false) pass
    let out := deliver E G (tensor uniformPair μ) uniformPair pass
    State (tensor (pairDM false false) μ) ∧ State (pairDM false false) ∧
    Isometry (pass (M := X × Y) (B := Pair)) ∧
    Conserves (sumLaw (sumLaw E G) energy) energy (sumLaw E G) pass ∧
    (∀ a b, good a b = target) ∧
    State (tensor uniformPair μ) ∧ State uniformPair ∧
    Invariant (sumLaw energy (sumLaw E G)) (tensor uniformPair μ) ∧
    Invariant energy uniformPair ∧
    (∀ a b, radius target (out a b) a b = if a = b then 1/4 else 0) ∧
    meanError out = 1/8 := by
  intro good out
  refine ⟨tensor_state (pair_state _ _) m, pair_state _ _, pass_iso,pass_energy _ _,
    fun _ _ => output E G (pair_state _ _) m _ _ _,tensor_state uniform_ok m,uniform_ok,
    tensor_fixed uniform_fixed h,uniform_fixed,?_⟩
  have z (a b : Bool) : out a b = blank := output E G uniform_ok m _ _ _
  simp only [meanError,z]
  exact ⟨blank_radius,sharp_radii.2.2.2.2⟩
end Pulse

end ClockNetwork.Intervene.Carrier
